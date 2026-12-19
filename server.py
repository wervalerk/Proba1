import os
import sys

for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS",
            "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS"):
    os.environ[key] = "1"

os.environ["MPLBACKEND"] = "Agg"

import asyncio
import csv
import json
import logging
import math
import re
import shutil
import smtplib
import ssl
import statistics as stat
import time
import uuid
import zipfile

from collections import Counter, defaultdict
from datetime import datetime
from email.message import EmailMessage
from pathlib import Path, PurePosixPath
from urllib.parse import urlparse

import psutil
from dotenv import load_dotenv

BASE = Path(__file__).resolve().parent
load_dotenv(BASE / ".env")

WORK = BASE / "bot_work"
WORK.mkdir(exist_ok=True)

MB = 1024 ** 2
WORKER = "--worker" in sys.argv
VERSION = "3.2 Compact"


def env(key, default):
    return int(os.getenv(key) or default)


TOKEN = os.getenv("BOT_TOKEN", "").strip()
ADMIN = env("ADMIN_ID", 0)
ALLOWED = {
    int(x.strip()) for x in os.getenv("ALLOWED_USERS", "").split(",")
    if x.strip().isdigit()
}

RAM = env("TOTAL_RAM_MB", 1024)
WORK_RAM = env("WORKER_RAM_MB", 450)
START_RAM = env("START_RAM_MB", 450)
STOP_RAM = env("STOP_RAM_MB", 800)
QUEUE = env("MAX_QUEUE", 5)
TIMEOUT = env("JOB_TIMEOUT", 600)
WAIT_TIME = env("QUEUE_TIMEOUT", 1200)

TXT_LIMIT = env("MAX_TXT_MB", 5) * MB
DXF_LIMIT = min(30, env("MAX_DXF_MB", 30)) * MB
POINT_LIMIT = env("MAX_POINTS", 20000)
SEG_LIMIT = env("MAX_SEGMENTS", 150000)
ENTITY_LIMIT = env("MAX_ENTITIES", 100000)
FREE_DISK = env("MIN_FREE_DISK_MB", 512)

SESSION_LIFE = env("SESSION_DAYS", 7) * 86400
OUTPUT_LIFE = env("OUTPUT_DAYS", 3) * 86400

SMTP_HOST = os.getenv("SMTP_HOST", "")
SMTP_PORT = env("SMTP_PORT", 465)
SMTP_USER = os.getenv("SMTP_USER", "")
SMTP_PASS = os.getenv("SMTP_PASSWORD", "")
SMTP_FROM = os.getenv("SMTP_FROM") or SMTP_USER

MAX_TOKEN = os.getenv("MAX_BOT_TOKEN", "")
MAX_API = os.getenv("MAX_API", "https://platform-api.max.ru").rstrip("/")

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s %(levelname)s %(name)s: %(message)s",
)
log = logging.getLogger("GEO_BOT")

for name in ("httpx", "ezdxf", "matplotlib"):
    logging.getLogger(name).setLevel(logging.WARNING)

if not WORKER:
    from telegram import (
        Update, BotCommand, MenuButtonCommands,
        InlineKeyboardButton as Button,
        InlineKeyboardMarkup as Keyboard,
    )
    from telegram.ext import Application, TypeHandler


# ============================================================
# КОНФИГУРАЦИЯ
# ============================================================

DEFAULT = {
    "swap_xy": True, "txt_unit": "m", "label": "id",
    "symbol": "cross_circle", "point_color": 1,
    "text_color": 3, "project_color": 8,
    "avoid_overlap": True, "mode3d": True,
    "scale": "auto", "cross": 0.7, "height": 0.45,
    "precision": 3, "zoom": False,
}

UNITS = {
    "m": 1, "mm": .001, "cm": .01, "km": 1000,
    "in": .0254, "ft": .3048, "yd": .9144,
}

DXF_UNITS = {1: "in", 2: "ft", 4: "mm", 5: "cm",
             6: "m", 7: "km", 10: "yd"}

FORMATS = {
    "ixyz": "№ X Y H", "xyz": "X Y H",
    "ixy": "№ X Y", "xy": "X Y",
}

COLORS = {
    1: "Красный", 2: "Жёлтый", 3: "Зелёный",
    4: "Голубой", 5: "Синий", 6: "Пурпурный",
    7: "Чёрный/белый", 8: "Серый",
}

PALETTE = [
    "", "#e53935", "#cfab00", "#169447", "#00a8b5",
    "#205aca", "#bd36bd", "#111111", "#888888",
]

OPTIONS = {
    "label": {
        "id": "Номер", "z": "Отметка",
        "both": "Номер + отметка", "none": "Без подписей",
    },
    "symbol": {
        "cross_circle": "Крест + круг", "cross": "Крест",
        "circle": "Круг", "dot": "Точка",
    },
    "point_color": COLORS,
    "text_color": COLORS,
    "project_color": COLORS,
    "precision": {i: str(i) for i in range(5)},
    "scale": {
        "auto": "Автоматически", "50": "1:50",
        "100": "1:100", "200": "1:200",
        "500": "1:500", "1000": "1:1000",
    },
}

NAMES = {
    "label": "🏷 Подписи", "symbol": "✚ Знак",
    "point_color": "🔴 Точки", "text_color": "🟢 Текст",
    "project_color": "🎨 Подложка",
    "precision": "🔢 Точность", "scale": "📏 Размеры",
}

TOGGLES = {
    "swap_xy": "🔄 X ↔ Y", "mode3d": "3D",
    "avoid_overlap": "Разнесение", "zoom": "Область съёмки",
}


class GeoError(Exception):
    pass


def unique():
    return uuid.uuid4().hex[:10]


def root(uid):
    p = WORK / f"user_{int(uid)}"
    for name in ("in", "out", "temp", "underlays"):
        (p / name).mkdir(parents=True, exist_ok=True)
    return p


def read(path, default=None):
    try:
        with Path(path).open(encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError, TypeError):
        return default


def write(path, data):
    path = Path(path)
    tmp = path.with_name(path.name + "." + unique() + ".tmp")
    try:
        with tmp.open("w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False,
                      allow_nan=False, separators=(",", ":"))
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)


def exists(s, value):
    if not value:
        return False
    try:
        p = Path(value).resolve()
        return p.is_relative_to(root(s["uid"]).resolve()) and p.is_file()
    except (OSError, TypeError, ValueError):
        return False


def settings(uid):
    data = read(root(uid) / "settings.json", {})
    result = DEFAULT.copy()

    if isinstance(data, dict):
        for k, v in data.items():
            if k not in DEFAULT:
                continue
            if k in OPTIONS and v not in OPTIONS[k]:
                if not (k == "scale" and v == "custom"):
                    continue
            if k == "txt_unit" and v not in UNITS:
                continue
            if k in TOGGLES and not isinstance(v, bool):
                continue
            if k in ("height", "cross"):
                if not isinstance(v, (int, float)) or not .001 <= v <= 100:
                    continue
            result[k] = v

    return result


def fresh(uid):
    return {
        "uid": uid, "settings": settings(uid), "screen": "main",
        "rev": unique(), "shift": [0., 0.], "angle": 0.,
        "dxf_unit": "m", "updated": time.time(),
    }


def session(uid):
    s = read(root(uid) / "session.json")
    if (not isinstance(s, dict) or s.get("uid") != uid
            or time.time() - s.get("updated", 0) > SESSION_LIFE):
        return fresh(uid)

    s["settings"] = settings(uid)
    s.setdefault("shift", [0., 0.])
    s.setdefault("angle", 0.)
    s.setdefault("dxf_unit", "m")
    s.setdefault("rev", unique())
    return s


def save(s, prefs=False):
    p = root(s["uid"])
    s["updated"] = time.time()
    if prefs:
        write(p / "settings.json", s["settings"])
    write(p / "session.json", s)


def invalidate(s, coordinates=False):
    for k in ("last_dxf", "last_pdf", "report",
              "pending_control", "email_target", "max_target"):
        s.pop(k, None)
    if coordinates:
        s.pop("stats", None)


def slots(s):
    data = read(root(s["uid"]) / "memory.json", {})
    if not isinstance(data, dict):
        return {}
    return {
        str(k): v for k, v in data.items()
        if str(k) in ("1", "2", "3", "4", "5")
        and isinstance(v, dict) and exists(s, v.get("file"))
    }


def outputs(s):
    return [Path(s[k]) for k in ("last_dxf", "last_pdf")
            if exists(s, s.get(k))]


# ============================================================
# TXT
# ============================================================

def decode(data):
    if data.startswith((b"\xff\xfe", b"\xfe\xff")):
        return data.decode("utf-16")

    sample = data[:2048]
    for offset, encoding in ((1, "utf-16-le"), (0, "utf-16-be")):
        part = sample[offset::2]
        if part and part.count(0) > len(part) * .3:
            return data.decode(encoding)

    for encoding in ("utf-8-sig", "cp1251"):
        try:
            return data.decode(encoding)
        except UnicodeDecodeError:
            pass

    raise GeoError("Не удалось определить кодировку TXT.")


def split_line(line):
    line = line.strip(" \r\n").lstrip("\ufeff")

    if not line or line.startswith(("#", "//")) or len(line) > 2048:
        return []

    sep = None
    if ";" in line:
        sep = ";"
    elif "\t" in line:
        sep = "\t"
    elif "," in line:
        if (not re.search(r"\s", line)
                or re.search(r",\s+", line)
                or ("." in line and line.count(",") >= 2)):
            sep = ","

    try:
        parts = (next(csv.reader([line], delimiter=sep,
                                 skipinitialspace=True))
                 if sep else line.split())
    except (csv.Error, StopIteration):
        return []

    parts = [v.strip().strip('"').strip() for v in parts]

    # Пустые столбцы после координат удаляются.
    # Внутренние пустые координаты не сдвигаются.
    while parts and not parts[-1]:
        parts.pop()

    return parts


def num(value):
    x = float(str(value).strip().replace("−", "-").replace(",", "."))
    if not math.isfinite(x) or abs(x) > 1e9:
        raise ValueError
    return x


def numbers(text):
    try:
        return [num(x) for x in re.split(r"[;\s]+", text.strip()) if x]
    except ValueError:
        raise GeoError("Введите числа через пробел.")


def rows(path):
    path = Path(path)
    if not path.is_file() or path.stat().st_size > TXT_LIMIT:
        raise GeoError("TXT отсутствует или превышает допустимый размер.")

    text = decode(path.read_bytes())
    for i, line in enumerate(text.splitlines(), 1):
        if line.strip() and not line.lstrip().startswith(("#", "//")):
            yield i, split_line(line)


def point(parts, fmt, index):
    offset = int(fmt.startswith("i"))
    has_z = fmt.endswith("z")

    if len(parts) < 2 + offset + int(has_z):
        raise ValueError

    pid = parts[0] if offset else str(index)

    if not pid or len(pid) > 60 or any(ord(c) < 32 for c in pid):
        raise ValueError

    return [
        pid, num(parts[offset]), num(parts[offset + 1]),
        num(parts[offset + 2]) if has_z else None,
    ]


def detect(path):
    counts = Counter()
    samples = []

    for i, parts in rows(path):
        if i > 1000:
            break

        if len(parts) < 2:
            continue

        candidates = (
            ("ixyz", "xyz", "ixy") if len(parts) >= 4
            else ("xyz", "ixy") if len(parts) == 3
            else ("xy",)
        )

        for fmt in candidates:
            try:
                point(parts, fmt, 1)
                key = "three" if fmt == "xyz" and len(parts) == 3 else fmt
                counts[key] += 1
                if len(samples) < 3:
                    samples.append(" | ".join(parts[:6])[:150])
                break
            except ValueError:
                continue

        if sum(counts.values()) >= 100:
            break

    if not counts:
        raise GeoError("Координаты не обнаружены. Проверьте формат TXT.")

    return {"format": counts.most_common(1)[0][0], "samples": samples}


def parse(s):
    pts, bad = [], []
    skipped = extras = 0
    fmt = s["format"]
    required = {"xy": 2, "xyz": 3, "ixy": 3, "ixyz": 4}[fmt]

    for i, parts in rows(s["txt_path"]):
        try:
            pts.append(point(parts, fmt, len(pts) + 1))
        except ValueError:
            skipped += 1
            if len(bad) < 10:
                bad.append(i)
            continue

        extras += int(len(parts) > required)

        if len(pts) > POINT_LIMIT:
            raise GeoError(f"Максимум {POINT_LIMIT} точек.")

    if not pts:
        raise GeoError("Нет координат выбранного формата.")

    path = root(s["uid"]) / "in" / f"points_{unique()}.json"
    write(path, pts)

    return {
        "points_path": str(path), "count": len(pts),
        "skipped": skipped, "skipped_rows": bad, "extras": extras,
    }


def points(s):
    raw = read(s.get("points_path"), [])
    if not raw:
        raise GeoError("Сначала загрузите TXT.")

    st = s["settings"]
    factor = UNITS[st["txt_unit"]]

    for p in raw:
        if st["swap_xy"]:
            p[1], p[2] = p[2], p[1]
        p[1] *= factor
        p[2] *= factor
        if p[3] is not None:
            p[3] *= factor

    return raw


def statistics(pts):
    xs = [p[1] for p in pts]
    ys = [p[2] for p in pts]
    zs = [p[3] for p in pts if p[3] is not None]
    out = []

    if len(pts) >= 8:
        cx, cy = stat.median(xs), stat.median(ys)
        ds = [math.hypot(x - cx, y - cy) for _, x, y, z in pts]
        q1, _, q3 = stat.quantiles(ds, n=4, method="inclusive")
        limit = q3 + max(10., 8 * (q3 - q1))
        out = [p[0] for p, d in zip(pts, ds) if d > limit]

    return {
        "n": len(pts), "x": [min(xs), max(xs)],
        "y": [min(ys), max(ys)],
        "z": [min(zs), max(zs)] if zs else None,
        "ids": len(pts) - len({p[0] for p in pts}),
        "xy": len(pts) - len({(round(p[1], 6), round(p[2], 6))
                            for p in pts}),
        "out": len(out), "out_ids": out[:10],
    }


# ============================================================
# ПОДЛОЖКА
# ============================================================

def unzip(s):
    source = Path(s["zip_path"])
    dest = root(s["uid"]) / "in" / f"project_{unique()}.dxf"

    try:
        with zipfile.ZipFile(source) as archive:
            items = archive.infolist()
            files = [v for v in items if not v.is_dir()]

            if len(items) > 20 or len(files) != 1:
                raise GeoError("ZIP должен содержать один DXF.")

            item = files[0]
            name = PurePosixPath(item.filename.replace("\\", "/"))

            if (name.is_absolute() or ".." in name.parts
                    or ":" in str(name) or name.suffix.lower() != ".dxf"
                    or item.flag_bits & 1
                    or ((item.external_attr >> 16) & 0o170000) == 0o120000
                    or item.compress_type not in (0, 8)
                    or item.file_size > DXF_LIMIT):
                raise GeoError("Недопустимый DXF или формат ZIP.")

            total = 0
            with archive.open(item) as src, dest.open("wb") as dst:
                while chunk := src.read(256 * 1024):
                    total += len(chunk)
                    if total > DXF_LIMIT:
                        raise GeoError("DXF превышает допустимый размер.")
                    dst.write(chunk)

        return {"underlay_path": str(dest), "underlay_name": name.name}

    except Exception:
        dest.unlink(missing_ok=True)
        raise
    finally:
        source.unlink(missing_ok=True)


def inspect(s):
    import ezdxf

    p = Path(s["underlay_path"])
    if p.stat().st_size > DXF_LIMIT:
        raise GeoError("Превышен размер DXF.")

    doc = ezdxf.readfile(p)
    n = len(doc.modelspace())

    if n > ENTITY_LIMIT:
        raise GeoError("Превышен лимит объектов DXF.")

    unit = DXF_UNITS.get(int(doc.header.get("$INSUNITS", 0)))
    return {"dxf_unit": unit or "m", "known": bool(unit), "entities": n}


SUPPORTED = {
    "LINE", "LWPOLYLINE", "POLYLINE", "ARC",
    "CIRCLE", "ELLIPSE", "SPLINE",
}


def entities(items, info, depth=0):
    if depth > 7:
        raise GeoError("Слишком сложная вложенность блоков.")

    for e in items:
        info["entities"] += 1

        if info["entities"] > ENTITY_LIMIT:
            raise GeoError("Слишком много объектов в подложке.")

        kind = e.dxftype()

        if kind == "INSERT":
            try:
                refs = e.multi_insert() if e.mcount > 1 else (e,)
                for ref in refs:
                    yield from entities(ref.virtual_entities(), info, depth + 1)
            except GeoError:
                raise
            except Exception:
                info["skipped"] += 1

        elif kind in SUPPORTED:
            yield e
        else:
            info["unsupported"] += 1


def geometry(s, target=None):
    import ezdxf
    import numpy as np
    from ezdxf.math import Matrix44
    from ezdxf.path import make_path

    lines = []
    info = dict(entities=0, segments=0, skipped=0, unsupported=0, fallback=0)
    path = s.get("underlay_path")

    if not path:
        return lines, info

    if not exists(s, path):
        raise GeoError("Файл подложки не найден.")

    st = s["settings"]
    doc = ezdxf.readfile(path)
    k = UNITS.get(s.get("dxf_unit"), 1)
    dx, dy = s["shift"]

    matrix = Matrix44.chain(
        Matrix44.scale(k, k, k),
        Matrix44.z_rotate(math.radians(s["angle"])),
        Matrix44.translate(dx, dy, 0),
    )

    attrs = {"layer": "PROJ", "color": st["project_color"]}

    for entity in entities(doc.modelspace(), info):
        try:
            e = entity.copy()
            e.transform(matrix)

            vertices = []
            for v in make_path(e).flattening(distance=.003, segments=4):
                xyz = (v.x, v.y, v.z)
                if not all(math.isfinite(n) and abs(n) < 1e10 for n in xyz):
                    raise ValueError

                vertices.append(xyz)
                if info["segments"] + len(vertices) - 1 > SEG_LIMIT:
                    raise GeoError(f"Превышен лимит {SEG_LIMIT} сегментов.")

            if len(vertices) < 2:
                continue

            info["segments"] += len(vertices) - 1

            if target is None:
                lines.append(np.asarray(vertices, dtype=float)[:, :2].copy())
                continue

            e.dxf.layer = "PROJ"
            e.dxf.color = st["project_color"]
            e.dxf.linetype = "BYLAYER"

            if e.dxf.hasattr("true_color"):
                e.dxf.discard("true_color")

            if st["mode3d"] or all(abs(v[2]) < 1e-9 for v in vertices):
                try:
                    target.add_foreign_entity(e, copy=True)
                    continue
                except Exception:
                    pass

            if st["mode3d"]:
                target.add_polyline3d(vertices, dxfattribs=attrs)
            else:
                target.add_lwpolyline(
                    [(v[0], v[1]) for v in vertices], dxfattribs=attrs
                )

            info["fallback"] += 1

        except GeoError:
            raise
        except Exception:
            info["skipped"] += 1

    if not info["segments"]:
        raise GeoError("Нет поддерживаемой геометрии DXF.")

    return lines, info


def profile(s):
    p = s.get("underlay_path")
    size = Path(p).stat().st_size / MB if p and Path(p).is_file() else 0

    if size > 15:
        return "Экономичный", 85, 300, 750
    if size > 5:
        return "Средний", 100, 600, 1500

    return "Обычный", 120, 1200, 2500


# ============================================================
# ПРОВЕРКА СОВМЕЩЕНИЯ
# ============================================================

def control(v):
    if len(v) not in (4, 8):
        raise GeoError("Введите 4 или 8 чисел.")

    x, y, a, b = v[:4]

    if len(v) == 4:
        return {"shift": [a - x, b - y], "angle": 0., "residual": 0.}

    X, Y, A, B = v[4:]
    d1, d2 = math.hypot(X - x, Y - y), math.hypot(A - a, B - b)

    if min(d1, d2) < 1e-8:
        raise GeoError("Контрольные точки совпадают.")

    angle = math.atan2(B - b, A - a) - math.atan2(Y - y, X - x)
    c, t = math.cos(angle), math.sin(angle)
    px, py = (x + X) / 2, (y + Y) / 2

    return {
        "angle": math.degrees(angle),
        "shift": [(a + A) / 2 - px * c + py * t,
                  (b + B) / 2 - px * t - py * c],
        "residual": abs(d1 - d2) / 2,
    }


def check(s):
    import numpy as np
    import shapely
    from shapely.strtree import STRtree

    pts = points(s)
    lines, info = geometry(s)

    if not lines:
        raise GeoError("Загрузите подложку.")

    shapes = [shapely.LineString(line) for line in lines]
    del lines

    tree = STRtree(shapes)
    xy = np.array([[p[1], p[2]] for p in pts])
    sample = xy[::max(1, math.ceil(len(pts) / profile(s)[3]))]

    def distances(data):
        query = shapely.points(data)
        indices = tree.nearest(query)
        return shapely.distance(query, tree.geometries.take(indices))

    d = distances(sample)
    reverse = distances(sample[:, ::-1])
    median = float(np.median(d))
    swapped = float(np.median(reverse))

    x1, y1, x2, y2 = shapely.total_bounds(shapes)
    center = (xy.min(axis=0) + xy.max(axis=0)) / 2

    bins = np.searchsorted([.1, .5, 1., 5.], d, side="left")

    return {
        **info, "median": median, "swapped": swapped,
        "minimum": float(d.min()), "maximum": float(d.max()),
        "average": float(d.mean()), "p90": float(np.percentile(d, 90)),
        "checked": len(d), "bins": np.bincount(bins, minlength=5).tolist(),
        "suggest_swap": swapped < median and (swapped <= 5 or swapped * 3 < median),
        "delta": [
            float(s["shift"][0] + center[0] - (x1 + x2) / 2),
            float(s["shift"][1] + center[1] - (y1 + y2) / 2),
        ],
    }


# ============================================================
# РАЗМЕРЫ И ПОДПИСИ
# ============================================================

def sizes(pts, st):
    scale = st["scale"]

    if scale == "custom":
        return st["cross"], st["height"]

    if scale != "auto":
        return float(scale) * .004, float(scale) * .0025

    if len(pts) < 2:
        return .7, .45

    import numpy as np
    import shapely
    from shapely.strtree import STRtree

    coords = np.array([[p[1], p[2]] for p in pts])
    objects = shapely.points(coords)
    tree = STRtree(objects)

    _, distances = tree.query_nearest(
        objects[::max(1, math.ceil(len(pts) / 2000))],
        exclusive=True, all_matches=False, return_distance=True,
    )

    distances = distances[distances > .01]

    if not len(distances):
        return .7, .45

    d = float(np.percentile(distances, 20))
    return max(.2, min(2., d * .28)), max(.12, min(1.25, d * .17))


def labels(pts, st, cross, height):
    if st["label"] == "none":
        return [], 0

    grid = defaultdict(list)
    cell = max(height * 5, cross)
    radius = cross / 2
    gap = radius + height * .35
    result, unresolved = [], 0

    def keys(box):
        a, b, c, d = box
        for i in range(math.floor(a / cell), math.floor(c / cell) + 1):
            for j in range(math.floor(b / cell), math.floor(d / cell) + 1):
                yield i, j

    def add(box):
        for key in keys(box):
            grid[key].append(box)

    def busy(box):
        a, b, c, d = box
        for key in keys(box):
            for x, y, X, Y in grid.get(key, ()):
                if a < X and c > x and b < Y and d > y:
                    return True
        return False

    if st["avoid_overlap"]:
        for _, x, y, z in pts:
            add((x - radius, y - radius, x + radius, y + radius))

    for pid, x, y, z in pts:
        htext = "" if z is None else f"{z:.{st['precision']}f}"
        text = {
            "id": pid, "z": htext, "both": f"{pid}  {htext}".strip()
        }[st["label"]]

        if not text:
            continue

        w = max(height, len(text) * height * .72)
        h = height * 1.3
        candidates = (
            (x + gap, y + gap), (x + gap, y - gap - h),
            (x - gap - w, y + gap), (x - gap - w, y - gap - h),
            (x - w / 2, y + gap), (x - w / 2, y - gap - h),
            (x + gap, y - h / 2), (x - gap - w, y - h / 2),
        )

        tx, ty = candidates[0]

        if st["avoid_overlap"]:
            for a, b in candidates:
                if not busy((a, b, a + w, b + h)):
                    tx, ty = a, b
                    break
            else:
                unresolved += 1

            add((tx, ty, tx + w, ty + h))

        result.append((tx, ty, z, text))

    return result, unresolved


def drawing_data(s):
    pts, st = points(s), s["settings"]
    cross, height = sizes(pts, st)
    texts, unresolved = labels(pts, st, cross, height)
    return pts, st, cross, height, texts, unresolved


# ============================================================
# ПРЕВЬЮ
# ============================================================

def preview(s):
    import matplotlib.pyplot as plt
    from matplotlib.collections import LineCollection

    pts, st, cross, height, texts, overlaps = drawing_data(s)
    lines, info = geometry(s)
    mode, dpi, limit, _ = profile(s)

    path = root(s["uid"]) / "temp" / f"view_{unique()}.png"
    fig, ax = plt.subplots(figsize=(11, 8))

    try:
        xs, ys = [p[1] for p in pts], [p[2] for p in pts]
        ax.update_datalim(list(zip(xs, ys)))

        if lines:
            collection = LineCollection(
                lines, colors=PALETTE[st["project_color"]], linewidths=.55
            )
            ax.add_collection(collection, autolim=not st["zoom"])

        x1, y1, x2, y2 = ax.dataLim.extents
        margin = max((x2 - x1) * .05, (y2 - y1) * .05,
                     cross * 2, height * 5, .5)

        ax.set_xlim(x1 - margin, x2 + margin)
        ax.set_ylim(y1 - margin, y2 + margin)
        ax.set_aspect("equal")
        ax.grid(True, alpha=.2)
        ax.ticklabel_format(useOffset=False, style="plain")
        ax.set(xlabel="X, м", ylabel="Y, м",
               title=f"GEO BOT — {len(pts)} точек")

        fig.tight_layout()
        fig.canvas.draw()

        transform = ax.transData.transform
        size = abs(transform((cross, 0))[0] - transform((0, 0))[0])
        size = max(1., size * 72 / fig.dpi)

        symbol = st["symbol"]
        color = PALETTE[st["point_color"]]

        if "cross" in symbol:
            ax.scatter(xs, ys, marker="+", s=size ** 2,
                       color=color, linewidths=.8)

        if "circle" in symbol:
            ax.scatter(xs, ys, marker="o", s=(size * .65) ** 2,
                       facecolors="none", edgecolors=color, linewidths=.65)

        if symbol == "dot":
            ax.scatter(xs, ys, color=color, s=3)

        font = size * height / cross
        drawn = 0

        if font >= 1.5:
            for x, y, z, text in texts[:limit]:
                ax.text(x, y, text, fontsize=min(font, 40),
                        color=PALETTE[st["text_color"]], clip_on=True)
                drawn += 1

        fig.savefig(path, dpi=dpi, facecolor="white")

    finally:
        plt.close(fig)

    return {
        **info, "path": str(path), "mode": mode, "drawn": drawn,
        "cross": cross, "height": height, "overlaps": overlaps,
    }


# ============================================================
# DXF И PDF
# ============================================================

def create_dxf(s):
    import ezdxf

    pts, st, cross, height, texts, overlaps = drawing_data(s)
    doc = ezdxf.new("R2010")
    doc.header["$INSUNITS"] = 6

    for layer, key in (("PROJ", "project_color"), ("POINTS", "point_color"),
                       ("TEXT", "text_color")):
        doc.layers.add(layer, color=st[key])

    msp = doc.modelspace()
    _, info = geometry(s, msp)

    block = doc.blocks.new("POINT_WITH_ID")
    r = cross / 2
    attrs = {"layer": "0", "color": 0}
    symbol = st["symbol"]

    if "cross" in symbol:
        block.add_line((-r, 0), (r, 0), dxfattribs=attrs)
        block.add_line((0, -r), (0, r), dxfattribs=attrs)

    if "circle" in symbol:
        block.add_circle((0, 0), r * .65, dxfattribs=attrs)

    if symbol == "dot":
        block.add_point((0, 0), dxfattribs=attrs)

    def elevation(z):
        return z if st["mode3d"] and z is not None else 0.

    for pid, x, y, z in pts:
        pos = (x, y, elevation(z))

        ref = msp.add_blockref(
            "POINT_WITH_ID", pos,
            dxfattribs={"layer": "POINTS", "color": st["point_color"]},
        )

        for tag, value in (("ID", pid), ("H", "" if z is None else f"{z:.6f}")):
            ref.add_attrib(tag, value, insert=pos,
                           dxfattribs={"flags": 1, "height": height,
                                       "layer": "POINTS"})

    for x, y, z, text in texts:
        msp.add_text(
            text, dxfattribs={"height": height, "layer": "TEXT",
                             "color": st["text_color"]},
        ).set_placement((x, y, elevation(z)))

    name = f"points_{datetime.now():%Y%m%d_%H%M%S}_{unique()[:4]}.dxf"
    p = root(s["uid"])
    tmp, dest = p / "temp" / name, p / "out" / name

    try:
        doc.saveas(tmp)
        os.replace(tmp, dest)
    finally:
        tmp.unlink(missing_ok=True)

    return {
        **info, "last_dxf": str(dest), "overlaps": overlaps,
        "cross": cross, "height": height,
    }


def create_pdf(s):
    import ezdxf
    import matplotlib.pyplot as plt
    from ezdxf.addons.drawing import matplotlib as drawing

    if not exists(s, s.get("last_dxf")):
        raise GeoError("Сначала создайте DXF.")

    source = Path(s["last_dxf"])
    dest = source.with_suffix(".pdf")
    tmp = root(s["uid"]) / "temp" / dest.name

    try:
        doc = ezdxf.readfile(source)
        drawing.qsave(doc.modelspace(), str(tmp),
                      dpi=150, bg="#FFFFFF", fg="#000000")

        if not tmp.is_file() or not tmp.stat().st_size:
            raise GeoError("PDF не сформирован.")

        os.replace(tmp, dest)

    finally:
        plt.close("all")
        tmp.unlink(missing_ok=True)

    return {"last_pdf": str(dest)}


# ============================================================
# EMAIL И MAX
# ============================================================

def email_send(s):
    files = outputs(s)

    if not SMTP_HOST or not SMTP_FROM:
        raise GeoError("Email не настроен.")
    if not files:
        raise GeoError("Нет готовых файлов.")
    if sum(p.stat().st_size for p in files) > 18 * MB:
        raise GeoError("Размер вложений превышает 18 МБ.")

    msg = EmailMessage()
    msg["From"], msg["To"] = SMTP_FROM, s["email_target"]
    msg["Subject"] = "GEO BOT — результаты обработки"
    msg.set_content("Во вложении результаты обработки геодезических точек.")

    for p in files:
        msg.add_attachment(
            p.read_bytes(), maintype="application",
            subtype="pdf" if p.suffix == ".pdf" else "octet-stream",
            filename=p.name,
        )

    ctx = ssl.create_default_context()
    if SMTP_PORT == 465:
        server = smtplib.SMTP_SSL(SMTP_HOST, SMTP_PORT,
                                  timeout=40, context=ctx)
    else:
        server = smtplib.SMTP(SMTP_HOST, SMTP_PORT, timeout=40)

    with server:
        if SMTP_PORT != 465:
            server.starttls(context=ctx)
        if SMTP_USER:
            server.login(SMTP_USER, SMTP_PASS)
        if server.send_message(msg):
            raise GeoError("Сервер отклонил письма.")

    return {"message": "✅ Письмо принято почтовым сервером."}


def max_send(s):
    import requests

    def trusted(url):
        p = urlparse(url)
        host = p.hostname or ""
        return (p.scheme == "https" and p.username is None
                and (host == "max.ru" or host.endswith(".max.ru")))

    if not MAX_TOKEN or not trusted(MAX_API):
        raise GeoError("MAX не настроен.")

    headers = {"Authorization": MAX_TOKEN}
    result = []

    def post(url, **kwargs):
        r = requests.post(url, allow_redirects=False, timeout=120, **kwargs)
        if not 200 <= r.status_code < 300:
            raise GeoError(f"MAX: HTTP {r.status_code}")
        return r.json()

    for path in outputs(s):
        try:
            url = post(MAX_API + "/uploads", headers=headers,
                       params={"type": "file"})["url"]

            if not trusted(url):
                raise GeoError("Неизвестный адрес загрузки MAX.")

            with path.open("rb") as f:
                token = post(url, files={"data": (path.name, f)})["token"]

            payload = {
                "text": path.name,
                "attachments": [{"type": "file", "payload": {"token": token}}],
            }

            for n in range(4):
                r = requests.post(
                    MAX_API + "/messages", headers=headers,
                    params={"user_id": s["max_target"]}, json=payload,
                    timeout=40, allow_redirects=False,
                )
                if "attachment.not.ready" in r.text and n < 3:
                    time.sleep(2)
                    continue
                if not 200 <= r.status_code < 300:
                    raise GeoError("MAX отклонил файл.")
                break

            result.append(f"✅ {path.name}")

        except Exception as exc:
            result.append(f"❌ {path.name}: {type(exc).__name__}")

    return {"message": "\n".join(result) or "Нет файлов."}


# ============================================================
# ИЗОЛИРОВАННАЯ ОБРАБОТКА И RAM
# ============================================================

JOBS = {
    "detect": lambda s: detect(s["txt_path"]),
    "parse": parse,
    "stats": lambda s: statistics(points(s)),
    "zip": unzip, "inspect": inspect,
    "check": check, "preview": preview,
    "dxf": create_dxf, "pdf": create_pdf,
    "email": email_send, "max": max_send,
}


def worker_main():
    req = read(sys.argv[-1])
    if not req:
        return

    try:
        result = JOBS[req["job"]](req["session"])
        response = {"ok": True, "result": result}

    except GeoError as exc:
        response = {"ok": False, "error": str(exc)}

    except MemoryError:
        response = {"ok": False, "error": "Недостаточно памяти."}

    except Exception as exc:
        if req["job"] not in ("email", "max"):
            log.exception("Ошибка операции %s", req["job"])
        response = {
            "ok": False,
            "error": f"Ошибка {req['job']}: {type(exc).__name__}",
        }

    write(req["response"], response)


def rss(pid):
    try:
        p = psutil.Process(pid)
        items = [p] + p.children(recursive=True)
    except psutil.Error:
        return 0.

    total = 0
    for item in items:
        try:
            total += item.memory_info().rss
        except psutil.Error:
            pass

    return total / MB


def memory():
    base = Path("/sys/fs/cgroup")
    paths = [base]

    try:
        for line in Path("/proc/self/cgroup").read_text().splitlines():
            if line.startswith("0::"):
                paths.insert(0, base / line[3:].lstrip("/"))
    except OSError:
        pass

    for p in paths:
        try:
            used = int((p / "memory.current").read_text()) / MB
            limit = int((p / "memory.max").read_text()) / MB
            if limit <= RAM * 2:
                return used, min(limit, RAM), "cgroup"
        except (ValueError, OSError):
            continue

    return rss(os.getpid()), RAM, "Только GEO BOT"


LOCKS = defaultdict(asyncio.Lock)
JOB_LOCK = asyncio.Lock()
WAITING = []
CANCEL = set()
ACTIVE = None
COUNT = ERRORS = 0
LAST = "Нет данных"
INSTANCE = None


async def terminate(proc):
    if proc is None or proc.returncode is not None:
        return
    try:
        proc.terminate()
        try:
            await asyncio.wait_for(proc.wait(), 3)
        except asyncio.TimeoutError:
            proc.kill()
            await proc.wait()
    except ProcessLookupError:
        pass


async def job(s, name):
    global ACTIVE, COUNT, ERRORS, LAST

    uid = s["uid"]
    if uid in WAITING or ACTIVE == uid:
        raise GeoError("Предыдущая операция ещё выполняется.")
    if len(WAITING) >= QUEUE:
        raise GeoError("Очередь заполнена.")

    WAITING.append(uid)
    acquired, proc, peak = False, None, 0.
    temp = root(uid) / "temp"
    request = temp / f"job_{unique()}.json"
    response = temp / f"result_{unique()}.json"
    deadline = time.monotonic() + WAIT_TIME

    try:
        while True:
            if uid in CANCEL:
                raise GeoError("Обработка отменена.")
            if time.monotonic() > deadline:
                raise GeoError("Превышено время ожидания очереди.")
            if WAITING[0] == uid and not JOB_LOCK.locked():
                await JOB_LOCK.acquire()
                acquired = True
                break
            await asyncio.sleep(.25)

        WAITING.remove(uid)
        ACTIVE = uid

        if shutil.disk_usage(WORK).free / MB < FREE_DISK:
            raise GeoError("Недостаточно свободного места.")

        used, limit, source = memory()
        if used > min(START_RAM, limit - WORK_RAM - 60):
            raise GeoError(f"Недостаточно памяти. Занято {used:.0f} МБ.")

        write(request, {"job": name, "session": s, "response": str(response)})

        start = time.monotonic()
        proc = await asyncio.create_subprocess_exec(
            sys.executable, str(Path(__file__).resolve()),
            "--worker", str(request),
            stdout=asyncio.subprocess.DEVNULL,
        )

        while proc.returncode is None:
            if uid in CANCEL:
                raise GeoError("Обработка отменена.")
            if time.monotonic() - start > TIMEOUT:
                raise GeoError("Превышено время обработки.")

            current = rss(proc.pid)
            peak = max(peak, current)
            used, limit, source = memory()

            if current > WORK_RAM:
                raise GeoError(f"Остановка: превышено {WORK_RAM} МБ RAM.")

            if used >= min(STOP_RAM, limit * .90):
                raise GeoError("Остановка: высокая нагрузка на память.")

            await asyncio.sleep(.25)

        await proc.wait()
        data = read(response)

        if not data:
            raise GeoError("Процесс завершился без результата. Проверьте RAM.")

        if not data.get("ok"):
            raise GeoError(data.get("error", "Ошибка обработки."))

        COUNT += 1
        LAST = f"{name}: {time.monotonic() - start:.1f} с, RSS {peak:.0f} МБ"
        return data["result"]

    except Exception:
        ERRORS += 1
        raise

    finally:
        await terminate(proc)
        request.unlink(missing_ok=True)
        response.unlink(missing_ok=True)

        if uid in WAITING:
            WAITING.remove(uid)
        if acquired:
            ACTIVE = None
            JOB_LOCK.release()


# ============================================================
# УНИВЕРСАЛЬНЫЕ МЕНЮ TELEGRAM
# ============================================================

HOME = ("🏠 Главное меню", "main")
STATS = ("📊 К точкам", "stats")
SETTINGS = ("⚙️ Настройки", "settings")
MEMORY = ("💾 Подложки", "memory")
PREVIEW = ("👁 Превью", "preview")
GENERATE = ("📦 Создать DXF + PDF", "generate")
CHECK = ("🔍 Проверить совмещение", "check")
TRANSFORM = ("🎯 Совмещение", "transform")
UPLOAD = ("📐 Загрузить DXF / ZIP", "upload_dxf")
NEW = ("📄 Новый файл", "new")


def pairs(items):
    return [items[i:i + 2] for i in range(0, len(items), 2)]


def yes(value):
    return "Да" if value else "Нет"


def active_points(s):
    return exists(s, s.get("points_path"))


async def say(u, text, **kw):
    return await u.effective_message.reply_text(text, **kw)


async def menu(u, s, state, text, rows, back=None):
    s["screen"], s["rev"] = state, unique()

    if back:
        rows = rows + [[("⬅️ Назад", back), HOME]]

    keys = Keyboard([
        [Button(title, callback_data=f"{s['rev']}:{action}")
         for title, action in row]
        for row in rows if row
    ])

    save(s)
    return await say(u, text, reply_markup=keys)


async def show(u, s, page):
    st = s["settings"]
    has = active_points(s)
    project = s.get("underlay_name", "Нет")
    back = "stats" if has else "main"

    if page == "main":
        rows = [[("📥 Загрузить TXT", "upload_txt")]]

        if has:
            rows += [[("📊 Продолжить работу", "stats")], [UPLOAD]]

        rows += [[SETTINGS, MEMORY], [NEW]]

        if outputs(s):
            rows.append([("📦 Результаты", "done")])

        return await menu(
            u, s, page,
            f"📐 GEO BOT {VERSION}\n\n"
            f"TXT → DXF / PDF\n\n"
            f"Точек: {s.get('count', 0)}\n"
            f"Подложка: {project}\nX ↔ Y: {yes(st['swap_xy'])}",
            rows,
        )

    if page == "format":
        d = s.get("detected", {})
        guess = FORMATS.get(d.get("format"), "Уточните формат")
        sample = "\n".join(d.get("samples", []))

        return await menu(
            u, s, page,
            f"📋 Структура TXT\n\n{sample}\n\n"
            f"Предположительно: {guess}\n"
            "Выберите формат. Дополнительные столбцы будут проигнорированы.",
            pairs([(name, f"fmt:{key}") for key, name in FORMATS.items()]),
            "main",
        )

    if page == "stats":
        if not has:
            return await show(u, s, "main")

        if "stats" not in s:
            s["stats"] = await job(s, "stats")

        d = s["stats"]

        text = (
            f"📊 {s.get('source_name', 'TXT')}\n\n"
            f"Формат: {FORMATS.get(s.get('format'), '')}\n"
            f"Принято: {d['n']}\n"
            f"Пропущено: {s.get('skipped', 0)}\n"
            f"Доп. столбцы: {s.get('extras', 0)} строк\n\n"
            f"X: {d['x'][0]:.4f} … {d['x'][1]:.4f}\n"
            f"Y: {d['y'][0]:.4f} … {d['y'][1]:.4f}\n"
        )

        if d["z"]:
            a, b = d["z"]
            text += f"H: {a:.4f} … {b:.4f}\nПерепад: {b - a:.4f} м\n"
        else:
            text += "Высоты отсутствуют\n"

        text += (
            f"\nПовторы №: {d['ids']}\nПовторы XY: {d['xy']}\n"
            f"Удалённые точки: {d['out']}\n"
            f"X ↔ Y: {yes(st['swap_xy'])}\n"
            f"Единицы TXT: {st['txt_unit']}\nПодложка: {project}"
        )

        if d["out_ids"]:
            text += "\nПроверить №: " + ", ".join(d["out_ids"])
        if s.get("skipped_rows"):
            text += "\nПропущены строки: " + ", ".join(
                map(str, s["skipped_rows"])
            )

        rows = [
            [("🔄 X ↔ Y", "swap"), ("📏 Единицы", "units")],
            [UPLOAD, MEMORY],
        ]

        if s.get("underlay_path"):
            rows += [[CHECK], [TRANSFORM, ("❌ Без DXF", "remove")]]

        rows += [
            [PREVIEW, SETTINGS], [GENERATE],
            [("📋 Изменить формат TXT", "format")], [HOME],
        ]

        return await menu(u, s, page, text, rows)

    if page == "settings":
        buttons = []
        for key, name in NAMES.items():
            value = OPTIONS[key].get(st[key], "Свои")
            buttons.append((f"{name}: {value}", f"choose:{key}"))

        buttons += [
            (f"{name}: {yes(st[key])}", f"toggle:{key}")
            for key, name in TOGGLES.items()
        ]

        rows = pairs(buttons) + [
            [("📏 Единицы", "units"), ("♻️ Сброс", "defaults")]
        ]

        if has:
            rows.append([STATS, PREVIEW])

        return await menu(
            u, s, page,
            "⚙️ Настройки оформления\n\n"
            "Нажмите параметр для изменения.\n"
            "Настройки сохраняются автоматически.",
            rows, "main",
        )

    if page.startswith("choose:"):
        key = page.split(":")[1]
        rows = pairs([(name, f"set:{key}:{value}")
                      for value, name in OPTIONS[key].items()])

        if key == "scale":
            rows += pairs([
                (f"{x} / {y}", f"preset:{x}:{y}")
                for x, y in ((.4, .3), (.6, .4), (.8, .5), (1.2, .75))
            ])
            rows.append([("✏️ Свои размеры", "custom")])

        return await menu(u, s, page, NAMES[key], rows, "settings")

    if page == "units":
        rows = [
            [(f"{name}: {unit}", f"unit:{key}:{unit}")
             for unit in ("m", "mm", "cm")]
            for key, name in (("txt", "TXT"), ("dxf", "DXF"))
        ]

        return await menu(
            u, s, page,
            f"📏 Единицы измерения\n\nTXT: {st['txt_unit']}\n"
            f"DXF: {s['dxf_unit']}\n\nРезультат в метрах.",
            rows, "stats" if has else "settings",
        )

    if page == "memory":
        data = slots(s)
        text, rows = "💾 Сохранённые подложки\n\n", []

        for i in range(1, 6):
            item = data.get(str(i))
            text += f"{i}. {item.get('name', 'DXF') if item else 'Свободно'}\n"
            row = []

            if item:
                row += [(f"📂 №{i}", f"load:{i}"),
                        (f"🗑 №{i}", f"delete:{i}")]

            if s.get("underlay_path"):
                row.append((f"💾 №{i}", f"save:{i}"))

            if row:
                rows.append(row)

        return await menu(u, s, page, text, rows + [[UPLOAD]], back)

    if page == "transform":
        x, y = s["shift"]

        return await menu(
            u, s, page,
            f"🎯 Преобразование подложки\n\n"
            f"ΔX: {x:.4f} м\nΔY: {y:.4f} м\n"
            f"Угол: {s['angle']:.6f}°\n\n"
            "Сначала поворот относительно начала координат, затем сдвиг.",
            [[("↔️ Сдвиг", "shift"), ("🔄 Поворот", "angle")],
             [("🎯 Контрольные точки", "control")],
             [("♻️ Сбросить преобразование", "reset_transform")],
             [CHECK]], "stats",
        )

    if page == "report":
        d = s["report"]
        x, y = d["delta"]
        b = d["bins"]

        text = (
            f"🔍 Проверено точек: {d['checked']}\n"
            f"Сегментов: {d['segments']}\n\n"
            f"Минимум: {d['minimum']:.3f} м\n"
            f"Медиана: {d['median']:.3f} м\n"
            f"Среднее: {d['average']:.3f} м\n"
            f"90%: {d['p90']:.3f} м\n"
            f"Максимум: {d['maximum']:.3f} м\n\n"
            f"До 0.1 м: {b[0]}\n0.1–0.5 м: {b[1]}\n"
            f"0.5–1 м: {b[2]}\n1–5 м: {b[3]}\nБолее 5 м: {b[4]}\n\n"
            f"При X ↔ Y: {d['swapped']:.3f} м\n"
            f"Грубый абсолютный сдвиг по центрам:\n{x:.4f} {y:.4f}\n\n"
            "Пространственная близость не является строительным допуском."
        )

        if d["suggest_swap"]:
            text += "\n⚠️ Проверьте перестановку осей."
        if d["median"] > 5:
            text += "\n⚠️ Возможно несовпадение систем координат."

        return await menu(
            u, s, page, text,
            [[("🔄 X ↔ Y", "swap_check"), TRANSFORM],
             [PREVIEW], [GENERATE]], "stats",
        )

    if page == "done":
        files = outputs(s)
        if not files:
            return await show(u, s, "main")

        text = "📦 Готовые файлы\n\n" + "\n".join(
            f"{p.name}\n{p.stat().st_size / MB:.2f} МБ" for p in files
        )

        rows = [[("📥 Отправить повторно", "resend")]]

        if not exists(s, s.get("last_pdf")):
            rows.append([("📄 Повторить PDF", "retry_pdf")])

        rows += [[("📧 Email", "email"), ("📨 MAX", "max")], [NEW]]

        return await menu(u, s, page, text, rows, back)

    return await show(u, s, "main")


# ============================================================
# ПОЛУЧЕНИЕ И ОТПРАВКА ФАЙЛОВ
# ============================================================

async def receive(u, s):
    doc = u.effective_message.document
    name = Path(doc.file_name or "file").name[:150]
    ext = Path(name).suffix.lower()

    limits = {".txt": TXT_LIMIT, ".dxf": min(DXF_LIMIT, 20 * MB),
              ".zip": 19 * MB}

    if ext not in limits:
        raise GeoError("Отправьте TXT, DXF или ZIP с одним DXF.")

    if doc.file_size and doc.file_size > limits[ext]:
        raise GeoError("Превышен размер файла. Большой DXF отправьте в ZIP.")

    if shutil.disk_usage(WORK).free / MB < FREE_DISK:
        raise GeoError("Недостаточно свободного места.")

    path = root(s["uid"]) / "in" / f"input_{unique()}{ext}"
    await say(u, "⏳ Получаю и проверяю файл…")

    try:
        f = await doc.get_file()
        await f.download_to_drive(custom_path=path, read_timeout=120)

        if path.stat().st_size > limits[ext]:
            raise GeoError("Превышен размер файла.")

        temp = dict(s)

        if ext == ".txt":
            temp["txt_path"] = str(path)
            detected = await job(temp, "detect")

            invalidate(s, True)

            for key in ("count", "points_path", "format", "skipped",
                        "skipped_rows", "extras"):
                s.pop(key, None)

            s.update(txt_path=str(path), source_name=name, detected=detected)
            save(s)
            return await show(u, s, "format")

        if ext == ".zip":
            temp["zip_path"] = str(path)
            temp.update(await job(temp, "zip"))
        else:
            temp.update(underlay_path=str(path), underlay_name=name)

        info = await job(temp, "inspect")
        invalidate(s)

        s.update(
            underlay_path=temp["underlay_path"],
            underlay_name=temp["underlay_name"],
            dxf_unit=info["dxf_unit"], shift=[0., 0.], angle=0.,
        )
        save(s)

        text = (f"✅ Подложка загружена\nОбъектов: {info['entities']}\n"
                f"Единицы: {info['dxf_unit']}")

        if not info["known"]:
            text += "\n⚠️ Уточните единицы DXF вручную."

        await say(u, text)
        return await show(u, s, "stats" if active_points(s) else "memory")

    except Exception:
        if str(path) not in (s.get("txt_path"), s.get("underlay_path")):
            path.unlink(missing_ok=True)
        raise


async def send_file(u, path):
    path = Path(path)

    if not path.is_file() or not path.stat().st_size:
        raise GeoError("Файл не найден.")

    if path.stat().st_size > 49 * MB:
        return await say(u, f"⚠️ {path.name} слишком большой для Telegram.")

    try:
        with path.open("rb") as f:
            await u.effective_message.reply_document(
                document=f, filename=path.name,
                read_timeout=180, write_timeout=180, connect_timeout=30,
            )
    except Exception:
        log.exception("Ошибка отправки файла")
        await say(u, f"⚠️ {path.name} создан, но отправить его не удалось.")


async def generate(u, s, retry=False):
    if not retry:
        await say(u, "⏳ 1/2 — формирование DXF…")
        result = await job(s, "dxf")

        s["last_dxf"] = result["last_dxf"]
        s.pop("last_pdf", None)
        save(s)

        await send_file(u, s["last_dxf"])

        if any(result[k] for k in ("skipped", "unsupported", "fallback")):
            await say(
                u, f"Подложка:\nПропущено: {result['skipped']}\n"
                f"Неподдерживаемых: {result['unsupported']}\n"
                f"Аппроксимировано: {result['fallback']}",
            )

    if s["uid"] not in CANCEL:
        await say(u, "⏳ 2/2 — формирование PDF…")

        try:
            s.update(await job(s, "pdf"))
            save(s)
            await send_file(u, s["last_pdf"])
        except GeoError as exc:
            await say(u, f"⚠️ DXF сохранён. PDF не создан:\n{exc}")

    return await show(u, s, "done")


async def send_preview(u, s):
    await say(u, "⏳ Формирую предварительный просмотр…")
    d = await job(s, "preview")
    path = Path(d["path"])

    try:
        with path.open("rb") as f:
            await u.effective_message.reply_photo(
                photo=f, read_timeout=90, write_timeout=90,
            )
    finally:
        path.unlink(missing_ok=True)

    return await menu(
        u, s, "preview",
        f"👁 Режим: {d['mode']}\n"
        f"Знак: {d['cross']:.3f} м\nТекст: {d['height']:.3f} м\n"
        f"Подписей на превью: {d['drawn']}\n"
        f"Возможных пересечений: {d['overlaps']}\n\n"
        "Количество мелких подписей на превью ограничено.",
        [[GENERATE], [SETTINGS, ("🔎 Изменить обзор", "zoom_preview")]],
        "stats",
    )


# ============================================================
# СОХРАНЁННЫЕ ПОДЛОЖКИ
# ============================================================

async def slot_action(u, s, operation, slot):
    if slot not in ("1", "2", "3", "4", "5"):
        raise GeoError("Неверный слот.")

    data = slots(s)
    p = root(s["uid"])
    item = data.get(slot)

    if operation == "save":
        if not exists(s, s.get("underlay_path")):
            raise GeoError("Сначала загрузите DXF.")

        source = Path(s["underlay_path"])
        dest = p / "underlays" / f"slot{slot}.dxf"

        if source.resolve() != dest.resolve():
            if shutil.disk_usage(p).free < FREE_DISK * MB + source.stat().st_size:
                raise GeoError("Недостаточно места для сохранения.")

            tmp = dest.with_suffix(".tmp")
            try:
                await asyncio.to_thread(shutil.copyfile, source, tmp)
                os.replace(tmp, dest)
            finally:
                tmp.unlink(missing_ok=True)

        data[slot] = {
            "file": str(dest), "name": s["underlay_name"],
            "units": s["dxf_unit"], "shift": s["shift"],
            "angle": s["angle"], "saved": time.time(),
        }

        await say(u, f"✅ Подложка №{slot} сохранена.")

    elif operation == "load":
        if not item:
            raise GeoError("Слот пуст.")

        s.update(
            underlay_path=item["file"],
            underlay_name=item.get("name", "DXF"),
            dxf_unit=item.get("units", "m"),
            shift=item.get("shift", [0., 0.]),
            angle=item.get("angle", 0.),
        )

        invalidate(s)
        return await show(u, s, "stats" if active_points(s) else "main")

    elif operation == "delete" and item:
        if s.get("underlay_path") == item["file"]:
            s.pop("underlay_path", None)
            s.pop("underlay_name", None)
            s.update(shift=[0., 0.], angle=0.)
            invalidate(s)

        path = Path(item["file"]).resolve()
        if path.is_relative_to((p / "underlays").resolve()):
            path.unlink(missing_ok=True)

        data.pop(slot)

    write(p / "memory.json", data)
    return await show(u, s, "memory")


# ============================================================
# ДЕЙСТВИЯ ПОЛЬЗОВАТЕЛЯ
# ============================================================

PROMPTS = {
    "upload_txt": (
        "📥 Отправьте TXT с координатами.\n"
        "Пустые столбцы в конце удаляются автоматически.", "main",
    ),
    "upload_dxf": (
        "📐 DXF до 20 МБ или ZIP до 19 МБ\n"
        "с одним DXF до 30 МБ.", "stats",
    ),
    "shift": (
        "Введите новый абсолютный сдвиг ΔX ΔY в метрах.\n"
        "Пример: 100.250 -25.730", "transform",
    ),
    "angle": (
        "Введите абсолютный угол в градусах.\n"
        "Положительный — против часовой стрелки.", "transform",
    ),
    "control": (
        "Контрольные точки в метрах:\n\n"
        "Xд1 Yд1 Xц1 Yц1\nXд2 Yд2 Xц2 Yц2\n\n"
        "Можно одну или две пары.\n"
        "д — исходная подложка до преобразования.\n"
        "ц — целевые координаты AutoCAD.", "transform",
    ),
    "custom": (
        "Введите размер знака и высоту текста в метрах.\n"
        "Пример: 0.7 0.45", "choose:scale",
    ),
    "email": ("Введите Email получателя.", "done"),
    "max": ("Введите числовой ID получателя MAX.", "done"),
}


async def action(u, s, data):
    st = s["settings"]
    op, *args = data.split(":")

    if op in ("main", "stats", "settings", "units", "memory",
              "transform", "format", "done", "choose", "report"):
        return await show(u, s, data)

    if op == "new":
        uid = s["uid"]
        s.clear()
        s.update(fresh(uid))
        op = "upload_txt"

    if op in PROMPTS:
        text, back = PROMPTS[op]

        if back == "stats" and not active_points(s):
            back = "main"

        return await menu(u, s, op, text, [], back)

    if op == "fmt":
        fmt = args[0]

        if fmt not in FORMATS or not exists(s, s.get("txt_path")):
            raise GeoError("Загрузите TXT заново.")

        result = await job({**s, "format": fmt}, "parse")
        invalidate(s, True)
        s.update(result, format=fmt)
        save(s)
        return await show(u, s, "stats")

    if op in ("save", "load", "delete"):
        return await slot_action(u, s, op, args[0])

    if op in ("set", "toggle", "preset", "defaults", "unit",
              "swap", "swap_check", "zoom_preview"):
        coordinate_change = False
        target = "settings"

        if op == "set":
            key, value = args
            choices = OPTIONS.get(key, {})
            valid = {str(k): k for k in choices}

            if value not in valid:
                raise GeoError("Недопустимая настройка.")

            st[key] = valid[value]

        elif op == "toggle":
            key = args[0]
            if key not in TOGGLES:
                raise GeoError("Неизвестная настройка.")
            st[key] = not st[key]
            coordinate_change = key == "swap_xy"

        elif op == "preset":
            st.update(scale="custom", cross=float(args[0]), height=float(args[1]))

        elif op == "defaults":
            s["settings"] = DEFAULT.copy()
            coordinate_change = True

        elif op == "unit":
            source, unit = args
            if unit not in UNITS:
                raise GeoError("Неизвестные единицы.")

            if source == "txt":
                st["txt_unit"] = unit
                coordinate_change = True
            else:
                s["dxf_unit"] = unit

            target = "units"

        elif op == "zoom_preview":
            st["zoom"] = not st["zoom"]
            save(s, True)
            return await send_preview(u, s)

        else:
            st["swap_xy"] = not st["swap_xy"]
            coordinate_change = True
            target = "stats"

        if not (op == "toggle" and args[0] == "zoom"):
            invalidate(s, coordinate_change)

        save(s, True)

        if op == "swap_check":
            return await action(u, s, "check")

        return await show(u, s, target)

    if op in ("remove", "reset_transform", "apply_control"):
        if op == "apply_control":
            d = s.get("pending_control")
            if not d:
                raise GeoError("Введите контрольные точки заново.")
            s.update(shift=d["shift"], angle=d["angle"])
        else:
            s.update(shift=[0., 0.], angle=0.)

        if op == "remove":
            s.pop("underlay_path", None)
            s.pop("underlay_name", None)

        invalidate(s)
        return await show(u, s, "stats" if op == "remove" else "transform")

    if op == "check":
        await say(u, "⏳ Проверяю совмещение…")
        s["report"] = await job(s, "check")
        return await show(u, s, "report")

    if op == "preview":
        return await send_preview(u, s)

    if op in ("generate", "retry_pdf"):
        return await generate(u, s, op == "retry_pdf")

    if op == "resend":
        for p in outputs(s):
            await send_file(u, p)
        return await show(u, s, "done")

    if op in ("confirm_email", "confirm_max"):
        kind = op.split("_")[1]
        key = f"{kind}_target"

        if not s.get(key):
            raise GeoError("Введите получателя заново.")

        if time.time() - s.get("last_send", 0) < 30:
            raise GeoError("Подождите 30 секунд.")

        temp = dict(s)
        s.pop(key, None)
        s["last_send"] = time.time()
        save(s)

        await say(u, "⏳ Отправляю файлы…")
        result = await job(temp, kind)
        await say(u, result["message"])
        return await show(u, s, "done")

    return await show(u, s, "main")


async def text_input(u, s, text):
    state = s.get("screen")

    if state in ("shift", "angle", "control", "custom"):
        v = numbers(text)

        if state == "control":
            d = control(v)
            s["pending_control"] = d

            return await menu(
                u, s, "confirm_control",
                f"🎯 ΔX: {d['shift'][0]:.5f} м\n"
                f"ΔY: {d['shift'][1]:.5f} м\n"
                f"Угол: {d['angle']:.7f}°\n"
                f"Остаток: {d['residual']:.5f} м\n"
                "Масштаб не изменяется.",
                [[("✅ Применить", "apply_control")]], "transform",
            )

        if state == "custom":
            if len(v) != 2 or not all(.001 <= n <= 100 for n in v):
                raise GeoError("Введите два размера от 0.001 до 100 м.")

            s["settings"].update(scale="custom", cross=v[0], height=v[1])
            invalidate(s)
            save(s, True)
            return await show(u, s, "settings")

        if state == "shift" and len(v) == 2:
            s["shift"] = v
        elif state == "angle" and len(v) == 1:
            s["angle"] = v[0] % 360
        else:
            raise GeoError("Неверное количество чисел.")

        invalidate(s)
        return await show(u, s, "transform")

    if state in ("email", "max"):
        if state == "email":
            from email_validator import validate_email, EmailNotValidError

            try:
                target = validate_email(text, check_deliverability=False).normalized
            except EmailNotValidError:
                raise GeoError("Некорректный Email.")
        else:
            if not text.isdigit() or len(text) > 20 or int(text) <= 0:
                raise GeoError("Введите числовой ID MAX.")
            target = int(text)

        s[f"{state}_target"] = target

        return await menu(
            u, s, f"confirm_{state}",
            f"Отправить готовые файлы получателю:\n{target}?",
            [[("✅ Отправить", f"confirm_{state}")]], "done",
        )

    return await show(u, s, "main")


# ============================================================
# КОМАНДЫ И ДИСПЕТЧЕР
# ============================================================

async def command(u, s, cmd):
    if cmd == "/cancel":
        uid = s["uid"]
        s.clear()
        s.update(fresh(uid))
        await say(u, "Сессия сброшена.\nНастройки и подложки сохранены.")

    if cmd == "/resume":
        if outputs(s):
            return await show(u, s, "done")
        if active_points(s):
            return await show(u, s, "stats")
        if exists(s, s.get("txt_path")):
            return await show(u, s, "format")

    if cmd == "/list":
        files = sorted(
            (p for p in (root(s["uid"]) / "out").iterdir()
             if p.is_file() and p.suffix.lower() in (".dxf", ".pdf")),
            key=lambda p: p.stat().st_mtime, reverse=True,
        )[:20]

        await say(u, "\n".join(
            f"{p.name} — {p.stat().st_size / MB:.2f} МБ" for p in files
        ) or "Готовых файлов пока нет.")

    page = {"/settings": "settings", "/memory": "memory"}.get(cmd, "main")
    return await show(u, s, page)


async def status(u):
    used, limit, source = memory()

    await say(
        u, f"🖥 GEO BOT {VERSION}\n\n"
        f"RAM: {used:.0f} / {limit:.0f} МБ\n"
        f"Источник: {source}\nWorker: {WORK_RAM} МБ\n"
        f"Порог остановки: {STOP_RAM} МБ\n"
        f"Свободно на диске: {shutil.disk_usage(WORK).free / MB:.0f} МБ\n\n"
        f"Обработка: {yes(ACTIVE is not None)}\n"
        f"Очередь: {len(WAITING)} / {QUEUE}\n"
        f"Выполнено: {COUNT}\nОшибок: {ERRORS}\n\n"
        f"Последняя операция:\n{LAST}",
    )


async def dispatch(u, context):
    if not u.effective_user or not u.effective_chat:
        return
    if u.effective_chat.type != "private" or not u.effective_message:
        return

    uid = u.effective_user.id
    q, msg = u.callback_query, u.effective_message
    text = (msg.text or "").strip()
    cmd = text.split()[0].split("@")[0].lower() if text.startswith("/") and not q else ""

    if ALLOWED and uid not in ALLOWED and uid != ADMIN:
        if q:
            return await q.answer("Нет доступа.", show_alert=True)
        return await say(u, "Доступ ограничен.")

    if cmd == "/status":
        if ADMIN and uid == ADMIN:
            return await status(u)
        return await say(u, "Команда администратора.")

    if cmd == "/stop":
        if uid in WAITING or uid == ACTIVE or LOCKS[uid].locked():
            CANCEL.add(uid)
            return await say(u, "🛑 Запрошена остановка обработки.")
        return await say(u, "Активных задач нет.")

    lock = LOCKS[uid]

    if lock.locked():
        if q:
            return await q.answer("Операция ещё выполняется.", show_alert=True)
        return await say(u, "⏳ Дождитесь окончания или отправьте /stop.")

    async with lock:
        CANCEL.discard(uid)
        s = session(uid)

        try:
            if q:
                revision, sep, data = (q.data or "").partition(":")

                if not sep or revision != s.get("rev"):
                    return await q.answer(
                        "Меню устарело. Используйте /resume.", show_alert=True
                    )

                await q.answer()
                return await action(u, s, data)

            if cmd:
                return await command(u, s, cmd)
            if msg.document:
                return await receive(u, s)
            if text:
                return await text_input(u, s, text)

            await say(u, "Отправьте TXT, DXF или ZIP.")

        except GeoError as exc:
            await say(u, f"⚠️ {exc}")

        except Exception:
            log.exception("Ошибка пользователя %s", uid)
            await say(u, "❌ Ошибка обработки. Используйте /resume или /start.")

        finally:
            CANCEL.discard(uid)


# ============================================================
# ОЧИСТКА ФАЙЛОВ
# ============================================================

def clean(p):
    now = time.time()
    session_file = p / "session.json"
    s = read(session_file, {})

    if not isinstance(s, dict):
        s = {}

    protected = set()

    if now - s.get("updated", 0) < SESSION_LIFE:
        for key in ("txt_path", "points_path", "underlay_path",
                    "last_dxf", "last_pdf"):
            if s.get(key):
                protected.add(Path(s[key]).resolve())
    else:
        session_file.unlink(missing_ok=True)

    for folder, age in (("temp", 3600), ("in", 86400), ("out", OUTPUT_LIFE)):
        directory = p / folder
        if not directory.is_dir():
            continue

        for f in directory.iterdir():
            try:
                if (f.is_file() and f.resolve() not in protected
                        and now - f.stat().st_mtime > age):
                    f.unlink(missing_ok=True)
            except OSError:
                pass


async def cleanup():
    while True:
        try:
            for p in WORK.glob("user_*"):
                if not p.is_dir() or not p.name[5:].isdigit():
                    continue

                lock = LOCKS[int(p.name[5:])]
                if not lock.locked():
                    async with lock:
                        await asyncio.to_thread(clean, p)

        except asyncio.CancelledError:
            raise
        except Exception:
            log.exception("Ошибка очистки")

        await asyncio.sleep(3600)


# ============================================================
# ЗАПУСК
# ============================================================

async def startup(app):
    commands = {
        "start": "Главное меню",
        "resume": "Продолжить работу",
        "settings": "Настройки",
        "memory": "Сохранённые подложки",
        "list": "Последние файлы",
        "cancel": "Сбросить сессию",
        "stop": "Остановить обработку",
    }

    try:
        await app.bot.set_my_commands(
            [BotCommand(k, v) for k, v in commands.items()]
        )

        if os.getenv("RESET_MENU", "1") == "1":
            await app.bot.set_chat_menu_button(
                menu_button=MenuButtonCommands()
            )
            if ADMIN:
                try:
                    await app.bot.set_chat_menu_button(
                        chat_id=ADMIN, menu_button=MenuButtonCommands()
                    )
                except Exception:
                    log.warning("Не удалось изменить меню администратора.")

    except Exception:
        log.exception("Ошибка установки меню Telegram")

    app.bot_data["cleanup"] = asyncio.create_task(cleanup())
    log.info("GEO BOT %s запущен", VERSION)


async def shutdown(app):
    task = app.bot_data.get("cleanup")
    if task:
        task.cancel()
        await asyncio.gather(task, return_exceptions=True)


async def error_handler(update, context):
    from telegram.error import Conflict

    exc = context.error

    if isinstance(exc, Conflict):
        log.error("Конфликт Telegram: другой процесс использует этот токен.")
        return

    log.error("Ошибка Telegram", exc_info=(type(exc), exc, exc.__traceback__))


def instance_lock():
    global INSTANCE

    try:
        import fcntl
    except ImportError:
        log.warning("Блокировка экземпляра недоступна.")
        return

    INSTANCE = (WORK / ".geo_bot.lock").open("a+")

    try:
        fcntl.flock(INSTANCE.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        raise SystemExit("Бот уже запущен в данном каталоге.")


def main():
    if not TOKEN or TOKEN.startswith(("ВАШ_", "ВСТАВЬ")):
        raise SystemExit("Не указан BOT_TOKEN.")

    instance_lock()

    app = (
        Application.builder()
        .token(TOKEN)
        .concurrent_updates(12)
        .connect_timeout(30)
        .read_timeout(60)
        .write_timeout(120)
        .post_init(startup)
        .post_shutdown(shutdown)
        .build()
    )

    app.add_handler(TypeHandler(Update, dispatch))
    app.add_error_handler(error_handler)

    app.run_polling(
        allowed_updates=["message", "callback_query"],
        timeout=30,
        drop_pending_updates=False,
    )


# ============================================================
# САМОПРОВЕРКА
# ============================================================

def self_test():
    source = [
        "0,9505.1690,2865.1403,169.0364,,,,,,,,,",
        "1,9500.9927,2867.6485,167.6719,,,,,,,,,",
        "2,9500.9936,2867.6472,170.4933,,,,,,,,,",
        "3,9500.6330,2867.2183,170.5290,,,,,,,,,",
        "4,9500.6311,2867.2189,167.9147,,,,,,,,,",
        "5,9500.8444,2866.8646,167.9905,,,,,,,,,",
        "6,9500.8416,2866.8654,170.4121,,,,,,,,,",
        "7,9501.7138,2866.1346,170.6000,,,,,,,,,",
    ]

    pts = [point(split_line(row), "ixyz", i + 1)
           for i, row in enumerate(source)]

    assert len(pts) == 8
    assert pts[0] == ["0", 9505.169, 2865.1403, 169.0364]
    assert statistics(pts)["z"] == [167.6719, 170.6]

    cases = [
        ("1;9505,169;2865,1403;169,0364;;;", "ixyz"),
        ("1 9505.169 2865.1403 169.0364", "ixyz"),
        ("1\t9505.169\t2865.1403\t169.0364", "ixyz"),
        ("T1,9505.169,2865.1403,169.0364,ST", "ixyz"),
        ("9505.169 2865.1403 169.0364", "xyz"),
        ("9505.169 2865.1403", "xy"),
        ("1 9505.169 2865.1403", "ixy"),
        ("1 9505,169 2865,1403 169,0364", "ixyz"),
    ]

    for line, fmt in cases:
        p = point(split_line(line), fmt, 1)
        assert abs(p[1] - 9505.169) < 1e-8
        assert abs(p[2] - 2865.1403) < 1e-8

    try:
        point(split_line("1,9505.169,,169.0364"), "ixyz", 1)
    except ValueError:
        pass
    else:
        raise AssertionError("Принята пустая координата.")

    d = control([0, 0, 10, 20, 1, 0, 10, 21])
    assert abs(d["angle"] - 90) < 1e-8
    assert abs(d["shift"][0] - 10) < 1e-8
    assert abs(d["shift"][1] - 20) < 1e-8

    print(f"GEO BOT {VERSION}")
    print("Точки пользователя: 8 — OK")
    print("Номер точки 0 — OK")
    print("Пустые столбцы — OK")
    print("Высотные отметки — OK")
    print("Дополнительные форматы TXT — OK")
    print("Контрольные точки — OK")
    print("Базовая самопроверка завершена.")


if __name__ == "__main__":
    if WORKER:
        worker_main()
    elif "--self-test" in sys.argv:
        self_test()
    else:
        main()
