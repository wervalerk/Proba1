#!/usr/bin/env python3

"""
GEO BOT 3.0
TXT → DXF + PDF

Python 3.11
Bothost.ru
2 CPU / 1 GB RAM

Один основной файл.
Вычисления выполняются отдельными процессами.
"""

from __future__ import annotations

import os

# Ограничение потоков математических библиотек
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["MPLBACKEND"] = "Agg"

import asyncio
import collections
import html
import json
import logging
import math
import re
import shutil
import smtplib
import ssl
import stat
import sys
import time
import zipfile

from datetime import datetime
from email.message import EmailMessage
from pathlib import Path
from uuid import uuid4
from urllib.parse import urlparse

import psutil

from dotenv import load_dotenv


# ============================================================
# ОСНОВНЫЕ НАСТРОЙКИ
# ============================================================

BASE_DIR = Path(__file__).resolve().parent

load_dotenv(BASE_DIR / ".env")

IS_WORKER = "--worker" in sys.argv

MB = 1024 * 1024

BOT_TOKEN = os.getenv("BOT_TOKEN", "").strip()

ADMIN_ID = int(os.getenv("ADMIN_ID", "0") or 0)

SMTP_HOST = os.getenv("SMTP_HOST", "").strip()
SMTP_PORT = int(os.getenv("SMTP_PORT", "465"))
SMTP_USER = os.getenv("SMTP_USER", "").strip()
SMTP_PASSWORD = os.getenv("SMTP_PASSWORD", "").strip()

SMTP_FROM = (
    os.getenv("SMTP_FROM", "").strip()
    or SMTP_USER
)

MAX_BOT_TOKEN = os.getenv(
    "MAX_BOT_TOKEN", ""
).strip()

MAX_API = os.getenv(
    "MAX_API",
    "https://platform-api.max.ru"
).rstrip("/")

ALLOWED_USERS = {
    int(value.strip())
    for value in os.getenv(
        "ALLOWED_USERS", ""
    ).split(",")
    if value.strip().isdigit()
}

WORK_DIR = BASE_DIR / "bot_work"

WORK_DIR.mkdir(
    parents=True,
    exist_ok=True,
)

# Память
TOTAL_RAM_MB = int(os.getenv("TOTAL_RAM_MB", "1024"))
WORKER_RAM_MB = int(os.getenv("WORKER_RAM_MB", "450"))
START_RAM_MB = int(os.getenv("START_RAM_MB", "450"))
STOP_RAM_MB = int(os.getenv("STOP_RAM_MB", "800"))

# Ограничения
MAX_TXT_SIZE = int(os.getenv("MAX_TXT_MB", "5")) * MB
MAX_DXF_SIZE = int(os.getenv("MAX_DXF_MB", "30")) * MB
MAX_ZIP_SIZE = 19 * MB

MAX_POINTS = int(os.getenv("MAX_POINTS", "20000"))
MAX_SEGMENTS = int(os.getenv("MAX_SEGMENTS", "150000"))
MAX_ENTITIES = int(os.getenv("MAX_ENTITIES", "100000"))

MAX_QUEUE = int(os.getenv("MAX_QUEUE", "5"))

JOB_TIMEOUT = int(os.getenv("JOB_TIMEOUT", "600"))
QUEUE_TIMEOUT = int(os.getenv("QUEUE_TIMEOUT", "1200"))

MIN_FREE_DISK_MB = int(
    os.getenv("MIN_FREE_DISK_MB", "512")
)

SESSION_DAYS = int(os.getenv("SESSION_DAYS", "7"))
OUTPUT_DAYS = int(os.getenv("OUTPUT_DAYS", "3"))

MEMORY_SLOTS = 5

MAX_NESTING = 7

NEAR_M = 5.0

FLAT_TOLERANCE = 0.003

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s %(levelname)s %(name)s %(message)s",
)

logging.getLogger("httpx").setLevel(logging.WARNING)

logger = logging.getLogger("GEO_BOT")


# ============================================================
# БИБЛИОТЕКИ TELEGRAM
# ============================================================

if not IS_WORKER:

    import requests

    from email_validator import (
        validate_email,
        EmailNotValidError,
    )

    from telegram import (
        Update,
        InlineKeyboardButton,
        InlineKeyboardMarkup,
    )

    from telegram.constants import ParseMode

    from telegram.ext import (
        Application,
        CallbackQueryHandler,
        CommandHandler,
        MessageHandler,
        filters,
    )


# ============================================================
# НАСТРОЙКИ ПОЛЬЗОВАТЕЛЕЙ
# ============================================================

DEFAULT_SETTINGS = {

    "swap_xy": True,

    "txt_unit": "m",

    "label": "id",

    "symbol": "cross_circle",

    "point_color": 1,

    "text_color": 3,

    "project_color": 8,

    "avoid_overlap": True,

    "mode3d": True,

    "scale": "auto",

    "cross": 0.7,

    "height": 0.45,

    "precision": 3,

    "zoom": False,

}

UNIT_SCALE = {

    "m": 1.0,

    "mm": 0.001,

    "cm": 0.01,

    "km": 1000.0,

    "ft": 0.3048,

    "in": 0.0254,

    "yd": 0.9144,

}

DXF_UNITS = {

    1: "in",

    2: "ft",

    4: "mm",

    5: "cm",

    6: "m",

    7: "km",

    10: "yd",

}

LABEL_NAMES = {

    "id": "Номер",

    "z": "Отметка",

    "both": "Номер + отметка",

    "none": "Без подписей",

}

SYMBOL_NAMES = {

    "cross_circle": "Крест + круг",

    "cross": "Крест",

    "circle": "Круг",

    "dot": "Точка",

}

COLOR_NAMES = {

    1: "Красный",

    2: "Жёлтый",

    3: "Зелёный",

    4: "Голубой",

    5: "Синий",

    6: "Пурпурный",

    7: "Чёрный/белый",

    8: "Серый",

}

MPL_COLORS = {

    1: "#e02020",

    2: "#b89b00",

    3: "#168b32",

    4: "#009ba5",

    5: "#2457db",

    6: "#ae259d",

    7: "#111111",

    8: "#808080",

}

SUPPORTED = {

    "LINE",

    "LWPOLYLINE",

    "POLYLINE",

    "ARC",

    "CIRCLE",

    "ELLIPSE",

    "SPLINE",

}


# ============================================================
# РАБОТА С ФАЙЛАМИ
# ============================================================

def user_dir(uid):

    folder = WORK_DIR / f"user_{uid}"

    for name in (

        "in",

        "out",

        "temp",

        "underlays",

    ):

        (folder / name).mkdir(
            parents=True,
            exist_ok=True,
        )

    return folder


def safe_name(name, ext):

    name = Path(name or "file").stem

    name = re.sub(

        r"[^A-Za-z0-9А-Яа-яЁё_.-]+",

        "_",

        name,

    )

    name = name.strip("._")[:60]

    return (name or "file") + ext


def read_json(path, default):

    try:

        return json.loads(
            Path(path).read_text("utf-8")
        )

    except (OSError, ValueError, TypeError):

        return default


def write_json(path, value):

    path = Path(path)

    temp = path.with_name(

        path.name + "." + uuid4().hex + ".tmp"

    )

    try:

        with temp.open("w", encoding="utf-8") as file:

            json.dump(

                value,

                file,

                ensure_ascii=False,

                allow_nan=False,

            )

        os.replace(temp, path)

    finally:

        temp.unlink(missing_ok=True)


def h(value):

    return html.escape(str(value))


def load_settings(uid):

    cfg = DEFAULT_SETTINGS.copy()

    saved = read_json(

        user_dir(uid) / "settings.json",

        {},

    )

    if isinstance(saved, dict):

        cfg.update(saved)

    return cfg


def save_settings(s):

    write_json(

        user_dir(s["uid"]) / "settings.json",

        s["settings"],

    )


def new_session(uid):

    return {

        "uid": uid,

        "settings": load_settings(uid),

        "screen": "main",

        "rev": uuid4().hex[:8],

        "shift": [0.0, 0.0],

        "angle": 0.0,

        "dxf_unit": None,

        "updated": time.time(),

    }


def load_session(uid):

    data = read_json(

        user_dir(uid) / "session.json",

        {},

    )

    if not data or not isinstance(data, dict):

        return new_session(uid)

    if (
        time.time() - data.get("updated", 0)
        > SESSION_DAYS * 86400
    ):

        return new_session(uid)

    cfg = DEFAULT_SETTINGS.copy()

    cfg.update(data.get("settings", {}))

    data["settings"] = cfg

    data["uid"] = uid

    return data


def save_session(s):

    s["updated"] = time.time()

    write_json(

        user_dir(s["uid"]) / "session.json",

        s,

    )


def has_points(s):

    value = s.get("points_path")

    return bool(
        value and Path(value).is_file()
    )


def has_underlay(s):

    value = s.get("underlay_path")

    return bool(
        value and Path(value).is_file()
    )


def invalidate(s):

    for name in (

        "last_dxf",

        "last_pdf",

        "report",

        "email_target",

    ):

        s.pop(name, None)


def remove_underlay(s):

    for key in (

        "underlay_path",

        "underlay_name",

        "report",

    ):

        s.pop(key, None)

    s["dxf_unit"] = None

    s["shift"] = [0.0, 0.0]

    s["angle"] = 0.0

    invalidate(s)


# ============================================================
# ПАМЯТЬ ПОДЛОЖЕК
# ============================================================

def load_memory(uid):

    raw = read_json(

        user_dir(uid) / "memory.json",

        {},

    )

    result = {}

    if not isinstance(raw, dict):

        return result

    for key, item in raw.items():

        try:

            slot = int(key)

            if not 1 <= slot <= MEMORY_SLOTS:

                continue

            if Path(item["file"]).is_file():

                result[slot] = item

        except (ValueError, KeyError, TypeError):

            continue

    return result


def save_memory(uid, memory):

    write_json(

        user_dir(uid) / "memory.json",

        {str(k): v for k, v in memory.items()},

    )


# ============================================================
# КОНТРОЛЬ ПАМЯТИ
# ============================================================

def read_number(path):

    try:

        value = Path(path).read_text().strip()

        if value == "max":

            return None

        return int(value)

    except (OSError, ValueError):

        return None


def process_memory(pid):

    try:

        return (

            psutil.Process(pid).memory_info().rss / MB

        )

    except (

        psutil.NoSuchProcess,

        psutil.AccessDenied,

    ):

        return 0.0


def tree_memory(pid):

    total = 0

    try:

        root = psutil.Process(pid)

        processes = [root] + root.children(
            recursive=True
        )

        for process in processes:

            try:

                total += process.memory_info().rss

            except (

                psutil.NoSuchProcess,

                psutil.AccessDenied,

            ):

                pass

    except (

        psutil.NoSuchProcess,

        psutil.AccessDenied,

    ):

        pass

    return total / MB


def cgroup_folders():

    folders = []

    try:

        text = Path(
            "/proc/self/cgroup"
        ).read_text()

        for line in text.splitlines():

            if line.startswith("0::"):

                relative = line.split(
                    "::", 1
                )[1].lstrip("/")

                folders.append(
                    Path("/sys/fs/cgroup") / relative
                )

    except OSError:

        pass

    folders.append(
        Path("/sys/fs/cgroup")
    )

    return folders


def memory_info():

    used = None

    maximum = TOTAL_RAM_MB

    source = "Процессы текущего бота"

    for folder in cgroup_folders():

        current = read_number(
            folder / "memory.current"
        )

        limit = read_number(
            folder / "memory.max"
        )

        if (

            current is not None

            and limit is not None

            and 0 < limit <= TOTAL_RAM_MB * MB * 2

        ):

            used = current / MB

            maximum = min(
                maximum,
                limit / MB,
            )

            source = "Контейнер хостинга"

            break

    if used is None:

        used = tree_memory(
            os.getpid()
        )

    return {

        "used": round(used, 1),

        "limit": round(maximum, 1),

        "main": round(
            process_memory(os.getpid()),
            1,
        ),

        "source": source,

        "disk": round(
            shutil.disk_usage(WORK_DIR).free / MB,
            1,
        ),

    }


# ============================================================
# ПРОФИЛИ ОБРАБОТКИ
# ============================================================

def processing_profile(s):

    size = 0

    if has_underlay(s):

        size = Path(
            s["underlay_path"]
        ).stat().st_size / MB

    if size > 15:

        return {

            "name": "Экономичный",

            "dpi": 85,

            "labels": 300,

            "cs_points": 750,

        }

    if size > 5:

        return {

            "name": "Средний",

            "dpi": 100,

            "labels": 600,

            "cs_points": 1500,

        }

    return {

        "name": "Обычный",

        "dpi": 120,

        "labels": 1200,

        "cs_points": 2500,

    }


# ============================================================
# ПАРСИНГ TXT
# ============================================================

def decode_bytes(data):

    if data.startswith(
        (b"\xff\xfe", b"\xfe\xff")
    ):

        return data.decode("utf-16")

    if data.startswith(b"\xef\xbb\xbf"):

        return data.decode("utf-8-sig")

    if b"\x00" in data:

        if data[1::2].count(0) > len(data) // 5:

            return data.decode("utf-16-le")

        if data[::2].count(0) > len(data) // 5:

            return data.decode("utf-16-be")

    for encoding in ("utf-8", "cp1251"):

        try:

            return data.decode(encoding)

        except UnicodeDecodeError:

            pass

    raise ValueError(
        "Не удалось определить кодировку TXT."
    )


def split_line(line):

    line = line.strip()

    if ";" in line:

        parts = line.split(";")

    elif "\t" in line:

        parts = line.split("\t")

    elif re.search(r",\s+", line):

        parts = re.split(r",\s*", line)

    elif re.search(r"\s", line):

        parts = re.split(r"\s+", line)

    else:

        parts = line.split(",")

    return [

        part.strip().strip('"')

        for part in parts

    ]


def number(value):

    result = float(

        str(value).strip().replace(",", ".")

    )

    if not math.isfinite(result):

        raise ValueError(
            "Некорректное число."
        )

    if abs(result) > 1_000_000_000:

        raise ValueError(
            "Слишком большое значение."
        )

    return result


def input_numbers(text, counts):

    parts = re.split(
        r"[\s;]+",
        text.strip(),
    )

    if len(parts) not in counts:

        raise ValueError(
            "Неверное количество чисел."
        )

    return [number(p) for p in parts]


def source_rows(path):

    path = Path(path)

    if path.stat().st_size > MAX_TXT_SIZE:

        raise ValueError(
            "TXT превышает допустимый размер."
        )

    text = decode_bytes(
        path.read_bytes()
    )

    for index, raw in enumerate(

        text.splitlines(),

        start=1,

    ):

        if index > MAX_POINTS * 5:

            raise ValueError(
                "Слишком много строк в TXT."
            )

        line = raw.strip()

        if not line:

            continue

        if line.startswith(("#", "//")):

            continue

        if len(line) > 2048:

            raise ValueError(
                f"Слишком длинная строка №{index}."
            )

        yield index, split_line(line)


def detect_format(path):

    counts = collections.Counter()

    sample = []

    rows = 0

    string_ids = 0

    for _, parts in source_rows(path):

        rows += 1

        if len(parts) not in (2, 3, 4):

            continue

        try:

            number(parts[-1])

            number(parts[-2])

        except ValueError:

            continue

        counts[len(parts)] += 1

        if len(parts) == 3:

            try:

                number(parts[0])

            except ValueError:

                string_ids += 1

        if len(sample) < 5:

            sample.append(
                " | ".join(parts)[:160]
            )

    if not counts:

        raise ValueError(
            "В файле не обнаружены координаты."
        )

    columns = counts.most_common(1)[0][0]

    if columns == 2:

        suggestion = "X Y"

    elif columns == 4:

        suggestion = "№ X Y H"

    elif string_ids > counts[3] / 2:

        suggestion = "№ X Y"

    else:

        suggestion = "№ X Y или X Y H"

    return {

        "rows": rows,

        "sample": sample,

        "suggestion": suggestion,

    }


def parse_points(path, mode):

    formats = {

        "xy": 2,

        "xyz": 3,

        "ixy": 3,

        "ixyz": 4,

    }

    if mode not in formats:

        raise ValueError(
            "Не выбран формат TXT."
        )

    points = []

    skipped = []

    for index, parts in source_rows(path):

        if len(parts) != formats[mode]:

            skipped.append(index)

            continue

        try:

            if mode.startswith("i"):

                pid = parts[0]

                values = parts[1:]

                if (

                    not pid

                    or len(pid) > 60

                    or any(ord(c) < 32 for c in pid)

                ):

                    raise ValueError

            else:

                pid = str(len(points) + 1)

                values = parts

            x = number(values[0])

            y = number(values[1])

            z = (

                number(values[2])

                if len(values) == 3

                else 0.0

            )

            points.append(
                [pid, x, y, z]
            )

        except (ValueError, IndexError):

            skipped.append(index)

            continue

        if len(points) > MAX_POINTS:

            raise ValueError(
                f"Допускается не более {MAX_POINTS} точек."
            )

    if not points:

        raise ValueError(
            "В выбранном формате не найдено точек."
        )

    return points, skipped


def effective_points(s, raw=None):

    if raw is None:

        raw = read_json(

            s["points_path"],

            [],

        )

    if not raw:

        raise ValueError(
            "Массив точек недоступен."
        )

    cfg = s["settings"]

    scale = UNIT_SCALE[
        cfg["txt_unit"]
    ]

    points = []

    for pid, x, y, z in raw:

        if cfg["swap_xy"]:

            x, y = y, x

        points.append(

            (

                str(pid),

                x * scale,

                y * scale,

                z * scale,

            )

        )

    return points


def point_statistics(points):

    import statistics

    ids = collections.Counter(
        p[0] for p in points
    )

    xy = collections.Counter(

        (round(p[1], 6), round(p[2], 6))

        for p in points

    )

    duplicates = [

        key

        for key, count in ids.items()

        if count > 1

    ]

    repeated_xy = sum(

        count - 1

        for count in xy.values()

        if count > 1

    )

    xs = [p[1] for p in points]

    ys = [p[2] for p in points]

    zs = [p[3] for p in points]

    outliers = []

    if len(points) >= 8:

        cx = statistics.median(xs)

        cy = statistics.median(ys)

        distances = [

            math.hypot(x - cx, y - cy)

            for _, x, y, _ in points

        ]

        q1, _, q3 = statistics.quantiles(

            distances,

            n=4,

            method="inclusive",

        )

        threshold = q3 + max(

            10.0,

            8 * (q3 - q1),

        )

        outliers = [

            points[i][0]

            for i, d in enumerate(distances)

            if d > threshold

        ]

    return {

        "count": len(points),

        "sample": points[:6],

        "duplicate_ids": duplicates[:10],

        "duplicate_count": len(duplicates),

        "repeated_xy": repeated_xy,

        "outliers": outliers[:10],

        "outlier_count": len(outliers),

        "xmin": min(xs),

        "xmax": max(xs),

        "ymin": min(ys),

        "ymax": max(ys),

        "zmin": min(zs),

        "zmax": max(zs),

    }


# ============================================================
# РАЗМЕРЫ УСЛОВНЫХ ОБОЗНАЧЕНИЙ
# ============================================================

def calculate_sizes(points, cfg):

    mode = cfg["scale"]

    if mode == "manual":

        return cfg["cross"], cfg["height"]

    if mode != "auto":

        scale = int(mode)

        return (

            4.0 * scale / 1000,

            2.5 * scale / 1000,

        )

    if len(points) < 2:

        return 0.7, 0.45

    import numpy as np

    from shapely import (

        STRtree,

        points as make_points,

    )

    coords = np.asarray(

        list({

            (x, y)

            for _, x, y, _ in points

        }),

        dtype=float,

    )

    if len(coords) < 2:

        return 0.7, 0.45

    geometries = make_points(coords)

    tree = STRtree(geometries)

    step = max(
        1,
        math.ceil(len(coords) / 2000),
    )

    _, distances = tree.query_nearest(

        geometries[::step],

        exclusive=True,

        all_matches=False,

        return_distance=True,

    )

    distances = distances[
        distances > 0.01
    ]

    if not len(distances):

        return 0.7, 0.45

    d = float(
        np.percentile(distances, 20)
    )

    cross = max(
        0.20,
        min(2.0, d * 0.28),
    )

    height = max(
        0.12,
        min(1.25, d * 0.17),
    )

    return round(cross, 3), round(height, 3)


# ============================================================
# ЧТЕНИЕ И ПРЕОБРАЗОВАНИЕ DXF
# ============================================================

def inspect_dxf(path):

    import ezdxf

    path = Path(path)

    if path.stat().st_size > MAX_DXF_SIZE:

        raise ValueError(
            "Подложка превышает допустимый размер."
        )

    doc = ezdxf.readfile(str(path))

    code = int(

        doc.header.get("$INSUNITS", 0) or 0

    )

    return {

        "unit": DXF_UNITS.get(code),

        "raw_unit": code,

        "entities": len(doc.modelspace()),

    }


def walk_entities(entities, counter, depth=0):

    if depth > MAX_NESTING:

        raise ValueError(
            "Слишком глубокая вложенность блоков DXF."
        )

    for entity in entities:

        counter[0] += 1

        if counter[0] > MAX_ENTITIES:

            raise ValueError(
                "Превышен лимит объектов DXF."
            )

        kind = entity.dxftype()

        if kind == "INSERT":

            if entity.mcount > 1:

                for insert in entity.multi_insert():

                    yield from walk_entities(

                        insert.virtual_entities(),

                        counter,

                        depth + 1,

                    )

            else:

                yield from walk_entities(

                    entity.virtual_entities(),

                    counter,

                    depth + 1,

                )

        elif kind in SUPPORTED:

            yield entity

        else:

            counter[1] += 1


def transformation(s):

    from ezdxf.math import Matrix44

    unit = s.get("dxf_unit")

    if unit not in UNIT_SCALE:

        raise ValueError(
            "Выберите единицы DXF."
        )

    k = UNIT_SCALE[unit]

    angle = math.radians(
        s.get("angle", 0.0)
    )

    dx, dy = s.get(
        "shift",
        [0.0, 0.0],
    )

    return Matrix44.chain(

        Matrix44.scale(k, k, k),

        Matrix44.z_rotate(angle),

        Matrix44.translate(dx, dy, 0.0),

    )


def read_geometry(s):

    import ezdxf
    import numpy as np

    from ezdxf.path import make_path

    path = Path(s["underlay_path"])

    if path.stat().st_size > MAX_DXF_SIZE:

        raise ValueError(
            "Слишком большой DXF."
        )

    doc = ezdxf.readfile(str(path))

    matrix = transformation(s)

    counter = [0, 0]

    segments = 0

    skipped = 0

    paths = []

    for entity in walk_entities(

        doc.modelspace(),

        counter,

    ):

        try:

            clone = entity.copy()

            clone.transform(matrix)

            geometry = make_path(clone)

            vertices = []

            for vertex in geometry.flattening(

                distance=FLAT_TOLERANCE

            ):

                if not all(

                    math.isfinite(v)

                    for v in (

                        vertex.x,

                        vertex.y,

                        vertex.z,

                    )

                ):

                    raise ArithmeticError

                vertices.append(

                    (

                        vertex.x,

                        vertex.y,

                    )

                )

                if (

                    segments

                    + len(vertices) - 1

                    > MAX_SEGMENTS

                ):

                    raise OverflowError

            if len(vertices) < 2:

                skipped += 1

                continue

            if geometry.is_closed:

                if vertices[0] != vertices[-1]:

                    vertices.append(
                        vertices[0]
                    )

            segments += len(vertices) - 1

            if segments > MAX_SEGMENTS:

                raise OverflowError

            paths.append(

                np.asarray(

                    vertices,

                    dtype=np.float64,

                )

            )

        except OverflowError:

            raise ValueError(

                f"Подложка содержит более "

                f"{MAX_SEGMENTS} сегментов."

            )

        except MemoryError:

            raise

        except Exception:

            skipped += 1

    if not paths:

        raise ValueError(
            "Не найдена поддерживаемая геометрия DXF."
        )

    return {

        "paths": paths,

        "segments": segments,

        "skipped": skipped,

        "unsupported": counter[1],

    }


# ============================================================
# ПРОВЕРКА СОВМЕЩЕНИЯ
# ============================================================

def check_coordinates(points, geom, limit):

    import numpy as np

    from shapely import (

        LineString,

        STRtree,

        points as make_points,

    )

    lines = [

        LineString(path)

        for path in geom["paths"]

        if len(path) >= 2

    ]

    tree = STRtree(lines)

    coords = np.asarray(

        [(p[1], p[2]) for p in points],

        dtype=np.float64,

    )

    step = max(

        1,

        math.ceil(len(coords) / limit),

    )

    sample = coords[::step]

    def distances(arr):

        _, d = tree.query_nearest(

            make_points(arr),

            all_matches=False,

            return_distance=True,

        )

        return d

    direct = distances(sample)

    swapped = distances(sample[:, ::-1])

    if not len(direct):

        raise ValueError(
            "Не удалось определить расстояния."
        )

    median = float(np.median(direct))

    swap_median = float(np.median(swapped))

    bounds = np.asarray(

        [line.bounds for line in lines]

    )

    cx = float(

        (coords[:, 0].min() + coords[:, 0].max()) / 2

    )

    cy = float(

        (coords[:, 1].min() + coords[:, 1].max()) / 2

    )

    dx = float(

        (bounds[:, 0].min() + bounds[:, 2].max()) / 2

    )

    dy = float(

        (bounds[:, 1].min() + bounds[:, 3].max()) / 2

    )

    return {

        "median": median,

        "swapped": swap_median,

        "minimum": float(direct.min()),

        "maximum": float(direct.max()),

        "average": float(direct.mean()),

        "p90": float(np.percentile(direct, 90)),

        "checked": len(direct),

        "segments": geom["segments"],

        "skipped": geom["skipped"],

        "unsupported": geom["unsupported"],

        "delta_center": [cx - dx, cy - dy],

        "ok": median <= NEAR_M,

        "suggest_swap": (

            median > NEAR_M

            and swap_median < median

            and (

                swap_median <= NEAR_M

                or swap_median * 3 <= median

            )

        ),

        "bins": [

            int(np.sum(direct <= 0.1)),

            int(np.sum(

                (direct > 0.1)

                & (direct <= 0.5)

            )),

            int(np.sum(

                (direct > 0.5)

                & (direct <= 1.0)

            )),

            int(np.sum(

                (direct > 1.0)

                & (direct <= 5.0)

            )),

            int(np.sum(direct > 5.0)),

        ],

    }


# ============================================================
# СОВМЕЩЕНИЕ ПО КОНТРОЛЬНЫМ ТОЧКАМ
# ============================================================

def control_transform(values):

    if len(values) == 4:

        x1, y1, x2, y2 = values

        return {

            "angle": 0.0,

            "shift": [

                x2 - x1,

                y2 - y1,

            ],

            "residual": 0.0,

        }

    if len(values) != 8:

        raise ValueError(
            "Необходимо 4 или 8 чисел."
        )

    ax, ay, bx, by, cx, cy, dx, dy = values

    source_length = math.hypot(

        cx - ax,

        cy - ay,

    )

    target_length = math.hypot(

        dx - bx,

        dy - by,

    )

    if min(source_length, target_length) < 0.001:

        raise ValueError(
            "Контрольные точки слишком близко."
        )

    angle = (

        math.atan2(dy - by, dx - bx)

        - math.atan2(cy - ay, cx - ax)

    )

    c = math.cos(angle)

    sn = math.sin(angle)

    sx = (ax + cx) / 2

    sy = (ay + cy) / 2

    tx = (bx + dx) / 2

    ty = (by + dy) / 2

    shift_x = tx - (sx * c - sy * sn)

    shift_y = ty - (sx * sn + sy * c)

    return {

        "angle": math.degrees(angle),

        "shift": [shift_x, shift_y],

        "residual": abs(

            source_length - target_length

        ) / 2,

    }


# ============================================================
# АВТОМАТИЧЕСКАЯ РАССТАНОВКА ПОДПИСЕЙ
# ============================================================

class LabelGrid:

    def __init__(self, cell):

        self.cell = max(cell, 0.001)

        self.grid = collections.defaultdict(list)

    def keys(self, box):

        x1, y1, x2, y2 = box

        a = math.floor(x1 / self.cell)

        b = math.floor(x2 / self.cell)

        c = math.floor(y1 / self.cell)

        d = math.floor(y2 / self.cell)

        for i in range(a, b + 1):

            for j in range(c, d + 1):

                yield i, j

    def insert(self, box):

        for key in self.keys(box):

            self.grid[key].append(box)

    def overlaps(self, box):

        x1, y1, x2, y2 = box

        for key in self.keys(box):

            for a, b, c, d in self.grid.get(key, ()):

                if (

                    x1 < c

                    and x2 > a

                    and y1 < d

                    and y2 > b

                ):

                    return True

        return False


def place_labels(points, cfg, cross, height):

    mode = cfg["label"]

    if mode == "none":

        return [], 0

    grid = LabelGrid(

        max(height * 6, cross * 2)

    )

    radius = cross / 2

    avoid = cfg["avoid_overlap"]

    if avoid:

        for _, x, y, _ in points:

            grid.insert(

                (

                    x - radius,

                    y - radius,

                    x + radius,

                    y + radius,

                )

            )

    result = []

    unresolved = 0

    precision = cfg["precision"]

    for pid, x, y, z in points:

        if mode == "id":

            lines = [str(pid)]

        elif mode == "z":

            lines = [f"{z:.{precision}f}"]

        else:

            lines = [

                str(pid),

                f"{z:.{precision}f}",

            ]

        width = max(

            height,

            max(len(t) for t in lines)

            * height * 0.82,

        )

        total_h = height * (

            1 + 1.35 * (len(lines) - 1)

        )

        gap = radius + height * 0.3

        candidates = [

            (x + gap, y + gap),

            (x - gap - width, y + gap),

            (x + gap, y - gap - total_h),

            (x - gap - width, y - gap - total_h),

            (x - width / 2, y + gap),

            (x - width / 2, y - gap - total_h),

            (x + gap, y - total_h / 2),

            (x - gap - width, y - total_h / 2),

        ]

        chosen = None

        for tx, ty in candidates:

            box = (

                tx,

                ty,

                tx + width,

                ty + total_h,

            )

            if not avoid or not grid.overlaps(box):

                chosen = (tx, ty, box)

                break

        if chosen is None:

            unresolved += 1

            tx, ty = candidates[0]

            chosen = (

                tx,

                ty,

                (tx, ty, tx + width, ty + total_h),

            )

        tx, ty, box = chosen

        if avoid:

            grid.insert(box)

        for index, text in enumerate(lines):

            yy = ty + (

                len(lines) - index - 1

            ) * height * 1.35

            result.append(

                (text, tx, yy, z)

            )

    return result, unresolved


# ============================================================
# ПРЕДПРОСМОТР PNG
# ============================================================

def create_preview(

    path,

    points,

    cfg,

    geom,

    labels,

    cross,

    height,

    profile,

):

    import numpy as np

    import matplotlib.pyplot as plt

    from matplotlib.collections import LineCollection

    dpi = profile["dpi"]

    fig, ax = plt.subplots(

        figsize=(11, 8.5),

        dpi=dpi,

    )

    try:

        xy = np.asarray(

            [(p[1], p[2]) for p in points],

            dtype=np.float64,

        )

        point_color = MPL_COLORS[cfg["point_color"]]

        text_color = MPL_COLORS[cfg["text_color"]]

        project_color = MPL_COLORS[cfg["project_color"]]

        xmin = float(xy[:, 0].min())

        xmax = float(xy[:, 0].max())

        ymin = float(xy[:, 1].min())

        ymax = float(xy[:, 1].max())

        if geom:

            paths = geom["paths"]

            ax.add_collection(

                LineCollection(

                    paths,

                    colors=project_color,

                    linewidths=0.55,

                    zorder=1,

                )

            )

            if not cfg["zoom"]:

                for p in paths:

                    xmin = min(
                        xmin,
                        float(p[:, 0].min()),
                    )

                    xmax = max(
                        xmax,
                        float(p[:, 0].max()),
                    )

                    ymin = min(
                        ymin,
                        float(p[:, 1].min()),
                    )

                    ymax = max(
                        ymax,
                        float(p[:, 1].max()),
                    )

        span = max(

            xmax - xmin,

            ymax - ymin,

            cross * 8,

            height * 12,

            1.0,

        )

        margin = max(

            span * 0.08,

            cross * 2,

            height * 5,

        )

        ax.set_xlim(

            xmin - margin,

            xmax + margin,

        )

        ax.set_ylim(

            ymin - margin,

            ymax + margin,

        )

        ax.set_aspect(
            "equal",
            adjustable="box",
        )

        ax.grid(

            True,

            linestyle="--",

            alpha=0.25,

        )

        ax.ticklabel_format(

            style="plain",

            useOffset=False,

        )

        ax.set_title(

            f"Точек: {len(points)} | "

            f"Крест: {cross:.3f} м | "

            f"Текст: {height:.3f} м",

            fontsize=10,

        )

        fig.tight_layout()

        fig.canvas.draw()

        pixels_per_m = (

            ax.bbox.height

            / (ax.get_ylim()[1] - ax.get_ylim()[0])

        )

        symbol = cfg["symbol"]

        if symbol in ("cross", "cross_circle"):

            offsets_x = np.array(

                [

                    [-cross / 2, 0],

                    [cross / 2, 0],

                ]

            )

            offsets_y = np.array(

                [

                    [0, -cross / 2],

                    [0, cross / 2],

                ]

            )

            for offset in (offsets_x, offsets_y):

                segments = (

                    xy[:, None, :]

                    + offset[None, :, :]

                )

                ax.add_collection(

                    LineCollection(

                        segments,

                        colors=point_color,

                        linewidths=0.9,

                        zorder=3,

                    )

                )

        if symbol in (

            "circle",

            "cross_circle",

            "dot",

        ):

            diameter = {

                "circle": cross,

                "cross_circle": cross * 0.26,

                "dot": cross * 0.16,

            }[symbol]

            marker_size = max(

                0.7,

                diameter * pixels_per_m * 72 / dpi,

            )

            ax.scatter(

                xy[:, 0],

                xy[:, 1],

                s=marker_size ** 2,

                facecolors=(

                    point_color

                    if symbol == "dot"

                    else "none"

                ),

                edgecolors=point_color,

                linewidths=0.7,

                zorder=4,

            )

        font_size = (

            height

            * pixels_per_m

            * 72

            / dpi

            / 0.75

        )

        label_step = max(

            1,

            math.ceil(

                len(labels) / profile["labels"]

            ),

        )

        if font_size >= 1.5:

            for text, x, y, _ in labels[::label_step]:

                ax.text(

                    x,

                    y,

                    text,

                    fontsize=font_size,

                    color=text_color,

                    ha="left",

                    va="bottom",

                    clip_on=True,

                    parse_math=False,

                    zorder=5,

                )

        fig.savefig(

            str(path),

            dpi=dpi,

            facecolor="white",

        )

    finally:

        plt.close(fig)


# ============================================================
# СОЗДАНИЕ DXF
# ============================================================

def add_underlay_to_dxf(msp, s):

    import ezdxf

    from ezdxf.path import make_path

    cfg = s["settings"]

    source = ezdxf.readfile(
        s["underlay_path"]
    )

    matrix = transformation(s)

    counter = [0, 0]

    skipped = 0

    fallback = 0

    total_segments = 0

    for entity in walk_entities(

        source.modelspace(),

        counter,

    ):

        try:

            clone = entity.copy()

            clone.transform(matrix)

            clone.dxf.layer = "PROJ"

            clone.dxf.color = 256

            clone.dxf.linetype = "BYLAYER"

            if clone.dxf.hasattr("true_color"):

                clone.dxf.discard("true_color")

            if cfg["mode3d"]:

                try:

                    msp.add_foreign_entity(

                        clone,

                        copy=True,

                    )

                    continue

                except Exception:

                    pass

            geometry = make_path(clone)

            vertices = []

            for v in geometry.flattening(

                distance=FLAT_TOLERANCE

            ):

                vertices.append(

                    (v.x, v.y, v.z)

                )

                if (

                    total_segments + len(vertices)

                    > MAX_SEGMENTS

                ):

                    raise OverflowError

            if len(vertices) < 2:

                skipped += 1

                continue

            total_segments += len(vertices) - 1

            closed = bool(geometry.is_closed)

            if (

                closed

                and len(vertices) > 2

                and math.dist(

                    vertices[0],

                    vertices[-1],

                ) < 1e-9

            ):

                vertices.pop()

            if (

                not cfg["mode3d"]

                and all(

                    abs(v[2]) < 1e-9

                    for v in vertices

                )

            ):

                try:

                    msp.add_foreign_entity(

                        clone,

                        copy=True,

                    )

                    continue

                except Exception:

                    pass

            fallback += 1

            if cfg["mode3d"]:

                msp.add_polyline3d(

                    vertices,

                    close=closed,

                    dxfattribs={

                        "layer": "PROJ",

                    },

                )

            else:

                msp.add_lwpolyline(

                    [(x, y) for x, y, _ in vertices],

                    close=closed,

                    dxfattribs={

                        "layer": "PROJ",

                    },

                )

        except OverflowError:

            raise ValueError(
                "Превышен лимит геометрии DXF."
            )

        except MemoryError:

            raise

        except Exception:

            skipped += 1

    return {

        "skipped": skipped,

        "unsupported": counter[1],

        "fallback": fallback,

    }


def create_dxf(

    path,

    s,

    points,

    labels,

    cross,

    height,

):

    import ezdxf

    from ezdxf import units

    cfg = s["settings"]

    doc = ezdxf.new("R2010")

    doc.units = units.M

    doc.header["$INSUNITS"] = 6

    msp = doc.modelspace()

    layers = {

        "PROJ": cfg["project_color"],

        "POINTS": cfg["point_color"],

        "TEXT": cfg["text_color"],

    }

    for name, color in layers.items():

        doc.layers.add(

            name,

            color=color,

        )

    info = {

        "skipped": 0,

        "unsupported": 0,

        "fallback": 0,

    }

    if has_underlay(s):

        info = add_underlay_to_dxf(

            msp,

            s,

        )

    block = doc.blocks.new(

        name="POINT_WITH_ID"

    )

    symbol = cfg["symbol"]

    half = cross / 2

    attrs = {

        "layer": "POINTS",

    }

    if symbol in ("cross", "cross_circle"):

        block.add_line(

            (-half, 0),

            (half, 0),

            dxfattribs=attrs,

        )

        block.add_line(

            (0, -half),

            (0, half),

            dxfattribs=attrs,

        )

    if symbol in ("circle", "cross_circle"):

        radius = (

            half

            if symbol == "circle"

            else cross * 0.13

        )

        block.add_circle(

            (0, 0),

            radius=radius,

            dxfattribs=attrs,

        )

    if symbol == "dot":

        radius = cross * 0.08

        for i in range(12):

            a = math.tau * i / 12

            b = math.tau * (i + 1) / 12

            block.add_solid(

                [

                    (0, 0),

                    (

                        radius * math.cos(a),

                        radius * math.sin(a),

                    ),

                    (

                        radius * math.cos(b),

                        radius * math.sin(b),

                    ),

                ],

                dxfattribs=attrs,

            )

    for tag in ("ID", "H"):

        block.add_attdef(

            tag=tag,

            insert=(0, 0),

            dxfattribs={

                "layer": "TEXT",

                "height": height,

                "flags": 1,

            },

        )

    for pid, x, y, z in points:

        insertion_z = (

            z if cfg["mode3d"]

            else 0.0

        )

        reference = msp.add_blockref(

            "POINT_WITH_ID",

            (x, y, insertion_z),

            dxfattribs={

                "layer": "POINTS",

            },

        )

        reference.add_auto_attribs(

            {

                "ID": str(pid),

                "H": f"{z:.6f}",

            }

        )

    for text, x, y, z in labels:

        insertion_z = (

            z if cfg["mode3d"]

            else 0.0

        )

        msp.add_text(

            str(text),

            dxfattribs={

                "layer": "TEXT",

                "insert": (x, y, insertion_z),

                "height": height,

            },

        )

    doc.saveas(str(path))

    return info


# ============================================================
# СОЗДАНИЕ PDF
# ============================================================

def create_pdf(dxf, pdf):

    import ezdxf

    import matplotlib.pyplot as plt

    from ezdxf.addons.drawing import (
        matplotlib as ezdxf_mpl
    )

    try:

        doc = ezdxf.readfile(str(dxf))

        ezdxf_mpl.qsave(

            doc.modelspace(),

            str(pdf),

            dpi=150,

            bg="#FFFFFF",

            fg="#000000",

        )

        return (

            pdf.is_file()

            and pdf.stat().st_size > 0

        )

    finally:

        plt.close("all")


# ============================================================
# ZIP-АРХИВЫ
# ============================================================

def extract_zip(archive, folder):

    archive = Path(archive)

    folder = Path(folder)

    if archive.stat().st_size > MAX_ZIP_SIZE:

        raise ValueError(
            "ZIP превышает 19 МБ."
        )

    if not zipfile.is_zipfile(archive):

        raise ValueError(
            "Некорректный ZIP."
        )

    output = None

    try:

        with zipfile.ZipFile(archive) as z:

            entries = z.infolist()

            if len(entries) > 20:

                raise ValueError(
                    "Слишком много объектов в ZIP."
                )

            files = [

                item

                for item in entries

                if not item.is_dir()

            ]

            if len(files) != 1:

                raise ValueError(
                    "В ZIP должен быть один DXF."
                )

            item = files[0]

            name = item.filename.replace(
                "\\", "/"
            )

            if (

                name.startswith("/")

                or ".." in name.split("/")

                or ":" in name

            ):

                raise ValueError(
                    "Недопустимый путь в ZIP."
                )

            if not name.lower().endswith(".dxf"):

                raise ValueError(
                    "Внутри ZIP должен быть DXF."
                )

            if item.flag_bits & 1:

                raise ValueError(
                    "ZIP с паролем не поддерживается."
                )

            if stat.S_ISLNK(
                item.external_attr >> 16
            ):

                raise ValueError(
                    "Ссылки в ZIP запрещены."
                )

            if item.compress_type not in (

                zipfile.ZIP_STORED,

                zipfile.ZIP_DEFLATED,

            ):

                raise ValueError(
                    "Используйте обычное ZIP-сжатие."
                )

            if not 0 < item.file_size <= MAX_DXF_SIZE:

                raise ValueError(
                    "Распакованный DXF превышает 30 МБ."
                )

            output = folder / (

                uuid4().hex[:10]

                + "_"

                + safe_name(name, ".dxf")

            )

            total = 0

            with z.open(item) as src:

                with output.open("xb") as dst:

                    while True:

                        data = src.read(256 * 1024)

                        if not data:

                            break

                        total += len(data)

                        if total > MAX_DXF_SIZE:

                            raise ValueError(
                                "Превышен лимит распаковки."
                            )

                        dst.write(data)

            if total != item.file_size:

                raise ValueError(
                    "Ошибка размера DXF."
                )

        return {

            "path": str(output),

            "name": Path(name).stem[:40],

        }

    except Exception:

        if output:

            output.unlink(missing_ok=True)

        raise


# ============================================================
# ОТДЕЛЬНЫЙ ВЫЧИСЛИТЕЛЬНЫЙ ПРОЦЕСС
# ============================================================

def execute_job(job):

    action = job["action"]

    s = job["session"]

    cfg = s["settings"]

    folder = user_dir(s["uid"])

    profile = processing_profile(s)

    if action == "detect":

        return detect_format(
            s["txt_path"]
        )

    if action == "parse":

        raw, skipped = parse_points(

            s["txt_path"],

            s["format"],

        )

        path = (

            folder / "in"

            / f"points_{uuid4().hex}.json"

        )

        write_json(path, raw)

        points = effective_points(s, raw)

        return {

            "path": str(path),

            "stats": point_statistics(points),

            "skipped": len(skipped),

            "skipped_rows": skipped[:15],

        }

    if action == "statistics":

        return point_statistics(

            effective_points(s)

        )

    if action == "zip":

        return extract_zip(

            s["archive_path"],

            folder / "in",

        )

    if action == "inspect":

        return inspect_dxf(

            s["underlay_path"]

        )

    if action == "pdf":

        dxf = Path(s["last_dxf"])

        if not dxf.is_file():

            raise ValueError(
                "DXF недоступен."
            )

        destination = dxf.with_suffix(".pdf")

        temp = (

            folder / "temp"

            / f"{uuid4().hex}.pdf"

        )

        try:

            success = create_pdf(

                dxf,

                temp,

            )

            if not success:

                raise ValueError(
                    "PDF не сформирован."
                )

            os.replace(temp, destination)

        finally:

            temp.unlink(missing_ok=True)

        return {

            "path": str(destination),

        }

    points = effective_points(s)

    if action == "check":

        geom = read_geometry(s)

        return check_coordinates(

            points,

            geom,

            profile["cs_points"],

        )

    cross, height = calculate_sizes(

        points,

        cfg,

    )

    labels, unresolved = place_labels(

        points,

        cfg,

        cross,

        height,

    )

    if action == "preview":

        geom = (

            read_geometry(s)

            if has_underlay(s)

            else None

        )

        png = (

            folder / "temp"

            / f"preview_{uuid4().hex}.png"

        )

        create_preview(

            png,

            points,

            cfg,

            geom,

            labels,

            cross,

            height,

            profile,

        )

        return {

            "path": str(png),

            "count": len(points),

            "cross": cross,

            "height": height,

            "unresolved": unresolved,

            "labels": len(labels),

            "profile": profile,

        }

    if action == "dxf":

        stamp = datetime.now().strftime(

            "%Y%m%d_%H%M%S"

        )

        name = (

            f"points_{stamp}_"

            f"{uuid4().hex[:4]}.dxf"

        )

        destination = folder / "out" / name

        temp = (

            folder / "temp"

            / f"{uuid4().hex}.dxf"

        )

        try:

            info = create_dxf(

                temp,

                s,

                points,

                labels,

                cross,

                height,

            )

            os.replace(temp, destination)

        finally:

            temp.unlink(missing_ok=True)

        return {

            "path": str(destination),

            "count": len(points),

            "unresolved": unresolved,

            "geometry": info,

        }

    raise ValueError(
        "Неизвестная операция."
    )


def worker_main():

    import contextlib

    try:

        data = sys.stdin.buffer.read(
            2 * MB
        )

        job = json.loads(
            data.decode("utf-8")
        )

        with contextlib.redirect_stdout(sys.stderr):

            result = execute_job(job)

        response = {

            "ok": True,

            "result": result,

        }

    except MemoryError:

        response = {

            "ok": False,

            "error": "Недостаточно оперативной памяти.",

        }

    except Exception as exc:

        logger.exception(
            "Ошибка вычислительного процесса"
        )

        response = {

            "ok": False,

            "error": str(exc)[:400],

        }

    sys.stdout.buffer.write(

        json.dumps(

            response,

            ensure_ascii=False,

            allow_nan=False,

        ).encode("utf-8")

    )


# ============================================================
# ОЧЕРЕДЬ И МОНИТОРИНГ ПРОЦЕССОВ
# ============================================================

JOB_LOCK = asyncio.Lock()

USER_LOCKS = {}

WAITING_USERS = []

CANCELLED = set()

ACTIVE_USER = None

LAST_JOB = {}

JOB_COUNT = 0

JOB_ERRORS = 0


async def stop_worker(process):

    if process.returncode is not None:

        return

    try:

        process.terminate()

    except ProcessLookupError:

        return

    try:

        await asyncio.wait_for(

            process.wait(),

            timeout=3,

        )

    except asyncio.TimeoutError:

        if process.returncode is None:

            try:

                process.kill()

            except ProcessLookupError:

                pass

            await process.wait()


async def read_limited(stream, limit):

    buffer = bytearray()

    overflow = False

    while True:

        chunk = await stream.read(65536)

        if not chunk:

            break

        available = limit - len(buffer)

        if available > 0:

            buffer.extend(
                chunk[:available]
            )

        if len(chunk) > max(0, available):

            overflow = True

    return bytes(buffer), overflow


async def communicate_worker(process, data):

    async def write_input():

        try:

            process.stdin.write(data)

            await process.stdin.drain()

        except (

            BrokenPipeError,

            ConnectionResetError,

        ):

            pass

        finally:

            process.stdin.close()

    parts = await asyncio.gather(

        write_input(),

        read_limited(
            process.stdout,
            2 * MB,
        ),

        read_limited(
            process.stderr,
            128 * 1024,
        ),

        process.wait(),

    )

    stdout, overflow = parts[1]

    stderr, _ = parts[2]

    if overflow:

        raise ValueError(
            "Слишком большой ответ процесса."
        )

    return stdout, stderr


async def run_job(action, s, context=None):

    global ACTIVE_USER

    global LAST_JOB

    global JOB_COUNT

    global JOB_ERRORS

    uid = s["uid"]

    if len(WAITING_USERS) >= MAX_QUEUE:

        raise ValueError(
            "Очередь заполнена. Попробуйте позднее."
        )

    ticket = {

        "uid": uid,

        "id": uuid4().hex,

    }

    WAITING_USERS.append(ticket)

    acquired = False

    process = None

    communication = None

    peak = 0.0

    queue_started = time.monotonic()

    started = queue_started

    success = False

    try:

        if (

            context

            and (

                JOB_LOCK.locked()

                or len(WAITING_USERS) > 1

            )

        ):

            await context.bot.send_message(

                uid,

                f"⏳ Задание в очереди.\n"

                f"Позиция: {len(WAITING_USERS)}\n"

                f"/stop — отменить",

            )

        while True:

            if uid in CANCELLED:

                raise ValueError(
                    "Задание отменено."
                )

            if (

                WAITING_USERS

                and WAITING_USERS[0] is ticket

                and not JOB_LOCK.locked()

            ):

                await JOB_LOCK.acquire()

                acquired = True

                WAITING_USERS.remove(ticket)

                ACTIVE_USER = uid

                break

            if (

                time.monotonic() - queue_started

                > QUEUE_TIMEOUT

            ):

                raise ValueError(
                    "Превышено время ожидания."
                )

            await asyncio.sleep(0.3)

        memory = memory_info()

        if memory["disk"] < MIN_FREE_DISK_MB:

            raise ValueError(
                "Недостаточно свободного места на диске."
            )

        start_limit = min(

            START_RAM_MB,

            memory["limit"] - WORKER_RAM_MB - 60,

        )

        if (

            start_limit <= 0

            or memory["used"] > start_limit

        ):

            raise ValueError(

                "Сервер сейчас загружен.\n"

                f"Используется RAM: {memory['used']} МБ.\n"

                "Повторите через несколько минут."

            )

        data = json.dumps(

            {

                "action": action,

                "session": s,

            },

            ensure_ascii=False,

            allow_nan=False,

        ).encode("utf-8")

        if len(data) >= 2 * MB:

            raise ValueError(
                "Превышен размер сессии."
            )

        process = await asyncio.create_subprocess_exec(

            sys.executable,

            str(Path(__file__).resolve()),

            "--worker",

            stdin=asyncio.subprocess.PIPE,

            stdout=asyncio.subprocess.PIPE,

            stderr=asyncio.subprocess.PIPE,

            cwd=str(BASE_DIR),

        )

        communication = asyncio.create_task(

            communicate_worker(

                process,

                data,

            )

        )

        started = time.monotonic()

        JOB_COUNT += 1

        while not communication.done():

            if uid in CANCELLED:

                raise ValueError(
                    "Обработка отменена."
                )

            worker_ram = tree_memory(
                process.pid
            )

            peak = max(
                peak,
                worker_ram,
            )

            memory = memory_info()

            if worker_ram > WORKER_RAM_MB:

                raise ValueError(

                    "Обработка остановлена для защиты RAM.\n"

                    f"Потребление процесса: {worker_ram:.1f} МБ.\n"

                    f"Лимит: {WORKER_RAM_MB} МБ.\n"

                    "Попробуйте упростить DXF."

                )

            stop_limit = min(

                STOP_RAM_MB,

                memory["limit"] * 0.90,

            )

            if memory["used"] >= stop_limit:

                raise ValueError(

                    "Обработка остановлена: "

                    "высокая загрузка оперативной памяти."

                )

            if time.monotonic() - started > JOB_TIMEOUT:

                raise ValueError(

                    f"Превышено время обработки "

                    f"{JOB_TIMEOUT} секунд."

                )

            await asyncio.sleep(0.25)

        stdout, stderr = await communication

        if process.returncode != 0:

            logger.error(

                "Worker failed: %s",

                stderr.decode(

                    "utf-8",

                    errors="replace",

                )[-2000:],

            )

            raise ValueError(

                "Вычислительный процесс остановлен.\n"

                "Возможна нехватка памяти или "

                "слишком сложная структура файла."

            )

        try:

            response = json.loads(

                stdout.decode("utf-8")

            )

        except (ValueError, UnicodeDecodeError):

            raise ValueError(

                "Ошибка получения результата обработки."

            )

        if not response.get("ok"):

            raise ValueError(

                response.get(

                    "error",

                    "Ошибка обработки.",

                )

            )

        success = True

        return response["result"]

    except BaseException:

        JOB_ERRORS += 1

        if process is not None:

            await stop_worker(process)

        if communication is not None:

            if not communication.done():

                communication.cancel()

            await asyncio.gather(

                communication,

                return_exceptions=True,

            )

        raise

    finally:

        if ticket in WAITING_USERS:

            WAITING_USERS.remove(ticket)

        CANCELLED.discard(uid)

        if acquired:

            LAST_JOB = {

                "action": action,

                "peak": round(peak, 1),

                "duration": round(

                    time.monotonic() - started,

                    2,

                ),

                "success": success,

            }

            logger.info(

                "Job=%s peak=%.1f MB success=%s",

                action,

                peak,

                success,

            )

            ACTIVE_USER = None

            JOB_LOCK.release()


# ============================================================
# EMAIL
# ============================================================

def output_files(s):

    value = s.get("last_dxf")

    if not value or not Path(value).is_file():

        raise ValueError(
            "Сначала создайте DXF."
        )

    paths = [Path(value)]

    if s.get("last_pdf"):

        pdf = Path(s["last_pdf"])

        if not pdf.is_file():

            raise ValueError(
                "PDF недоступен."
            )

        paths.append(pdf)

    return paths


def send_email(address, paths):

    if not all(

        (

            SMTP_HOST,

            SMTP_USER,

            SMTP_PASSWORD,

            SMTP_FROM,

        )

    ):

        raise ValueError(
            "SMTP не настроен."
        )

    if sum(

        p.stat().st_size

        for p in paths

    ) > 18 * MB:

        raise ValueError(
            "Общий размер вложений превышает 18 МБ."
        )

    msg = EmailMessage()

    msg["From"] = SMTP_FROM

    msg["To"] = address

    msg["Subject"] = "Геодезические точки DXF + PDF"

    msg.set_content(

        "Во вложении файлы, созданные геодезическим ботом."

    )

    for path in paths:

        subtype = (

            "pdf"

            if path.suffix.lower() == ".pdf"

            else "octet-stream"

        )

        msg.add_attachment(

            path.read_bytes(),

            maintype="application",

            subtype=subtype,

            filename=path.name,

        )

    tls = ssl.create_default_context()

    if SMTP_PORT == 465:

        with smtplib.SMTP_SSL(

            SMTP_HOST,

            SMTP_PORT,

            timeout=45,

            context=tls,

        ) as server:

            server.login(

                SMTP_USER,

                SMTP_PASSWORD,

            )

            refused = server.send_message(msg)

    else:

        with smtplib.SMTP(

            SMTP_HOST,

            SMTP_PORT,

            timeout=45,

        ) as server:

            server.ehlo()

            server.starttls(context=tls)

            server.ehlo()

            server.login(

                SMTP_USER,

                SMTP_PASSWORD,

            )

            refused = server.send_message(msg)

    if refused:

        raise ValueError(
            "Получатель отклонён почтовым сервером."
        )


# ============================================================
# MAX
# ============================================================

def send_max(user_id, paths):

    if not MAX_BOT_TOKEN:

        raise ValueError(
            "MAX не настроен."
        )

    headers = {

        "Authorization": MAX_BOT_TOKEN,

    }

    result = []

    for path in paths:

        try:

            response = requests.post(

                f"{MAX_API}/uploads",

                params={"type": "file"},

                headers=headers,

                timeout=30,

            )

            response.raise_for_status()

            upload_data = response.json()

            url = upload_data.get("url")

            if not url:

                raise ValueError

            parsed = urlparse(url)

            hostname = parsed.hostname or ""

            if (

                parsed.scheme != "https"

                or not (

                    hostname == "max.ru"

                    or hostname.endswith(".max.ru")

                )

            ):

                raise ValueError

            with path.open("rb") as file:

                upload = requests.post(

                    url,

                    files={

                        "data": (

                            path.name,

                            file,

                            "application/octet-stream",

                        )

                    },

                    timeout=120,

                    allow_redirects=False,

                )

            if not 200 <= upload.status_code < 300:

                raise ValueError

            token = (

                upload.json().get("token")

                or upload_data.get("token")

            )

            if not token:

                raise ValueError

            payload = {

                "text": f"Файл: {path.name}",

                "attachments": [

                    {

                        "type": "file",

                        "payload": {

                            "token": token,

                        },

                    }

                ],

            }

            success = False

            for attempt in range(4):

                sent = requests.post(

                    f"{MAX_API}/messages",

                    params={"user_id": user_id},

                    headers=headers,

                    json=payload,

                    timeout=30,

                )

                if 200 <= sent.status_code < 300:

                    success = True

                    break

                if (

                    "attachment.not.ready"

                    not in sent.text.lower()

                ):

                    break

                time.sleep(2 + attempt)

            result.append(

                (path.name, success)

            )

        except Exception:

            logger.warning(
                "MAX upload failed: %s",
                path.name,
            )

            result.append(

                (path.name, False)

            )

    return result


# ============================================================
# КЛАВИАТУРЫ TELEGRAM
# ============================================================

def keyboard(s, rows):

    return InlineKeyboardMarkup(

        [

            [

                InlineKeyboardButton(

                    text,

                    callback_data=(

                        f"{s['rev']}:{action}"

                    ),

                )

                for text, action in row

            ]

            for row in rows

        ]

    )


def main_rows(s):

    rows = [

        [

            ("📥 Загрузить TXT", "upload"),

        ],

    ]

    if has_points(s):

        rows.extend(

            [

                [

                    ("📐 Продолжить работу", "preview"),

                ],

                [

                    ("📊 Проверка точек", "statistics"),

                ],

            ]

        )

    if s.get("last_dxf"):

        rows.append(

            [

                ("📁 Последний результат", "done"),

            ]

        )

    rows.extend(

        [

            [

                ("⚙️ Настройки", "settings"),

                ("💾 Подложки", "memory"),

            ],

            [

                ("📄 Новый файл", "reset"),

            ],

        ]

    )

    return rows


def preview_rows(s):

    rows = [

        [

            ("✅ Создать DXF + PDF", "create"),

        ],

        [

            ("🔄 Поменять X↔Y", "swap"),

            ("📐 Размеры", "sizes"),

        ],

        [

            ("🎨 Оформление", "settings"),

            ("📊 Точки", "statistics"),

        ],

    ]

    if has_underlay(s):

        rows.extend(

            [

                [

                    ("🔎 Проверка СК", "report"),

                    ("🔁 Пересчитать", "recheck"),

                ],

                [

                    ("✏️ Сдвиг X0 Y0", "shift"),

                    ("🔃 Поворот", "angle"),

                ],

                [

                    ("🎯 Контрольные точки", "control"),

                ],

                [

                    ("📏 Единицы DXF", "dxf_units"),

                    ("🔍 Изменить вид", "zoom"),

                ],

                [

                    ("📂 Другая подложка", "underlay"),

                    ("❌ Убрать", "remove"),

                ],

            ]

        )

    else:

        rows.append(

            [

                ("📂 Добавить DXF-подложку", "underlay"),

            ]

        )

    rows.append(

        [

            ("📄 Новый файл", "reset"),

            ("🏠 Меню", "main"),

        ]

    )

    return rows


def settings_rows(s):

    cfg = s["settings"]

    rows = [

        [

            (

                f"📝 {LABEL_NAMES[cfg['label']]}",

                "cycle_label",

            ),

        ],

        [

            (

                f"📍 {SYMBOL_NAMES[cfg['symbol']]}",

                "cycle_symbol",

            ),

        ],

        [

            (

                f"Точки: {COLOR_NAMES[cfg['point_color']]}",

                "cycle_point_color",

            ),

        ],

        [

            (

                f"Текст: {COLOR_NAMES[cfg['text_color']]}",

                "cycle_text_color",

            ),

        ],

        [

            (

                f"Подложка: {COLOR_NAMES[cfg['project_color']]}",

                "cycle_project_color",

            ),

        ],

        [

            (

                "✅ Разнесение подписей"

                if cfg["avoid_overlap"]

                else "❌ Разнесение подписей",

                "toggle_overlap",

            ),

        ],

        [

            (

                "📦 Пространственный DXF"

                if cfg["mode3d"]

                else "📄 Плоский DXF",

                "toggle_3d",

            ),

        ],

        [

            (

                f"Знаков отметки: {cfg['precision']}",

                "precision",

            ),

        ],

        [

            ("📐 Размеры", "sizes"),

            ("📏 Единицы TXT", "txt_units"),

        ],

        [

            (

                "🔄 Оси X↔Y"

                if cfg["swap_xy"]

                else "🔄 Исходные оси",

                "settings_swap",

            ),

        ],

    ]

    if has_points(s):

        rows.append(

            [

                ("✅ Применить и показать", "preview"),

            ]

        )

    rows.append(

        [

            ("↩️ Сброс настроек", "defaults"),

            ("🏠 Меню", "main"),

        ]

    )

    return rows


def sizes_rows():

    return [

        [

            ("🤖 Автоматически", "size_auto"),

        ],

        [

            ("0.4 / 0.3", "preset_04"),

            ("0.6 / 0.4", "preset_06"),

        ],

        [

            ("0.8 / 0.5", "preset_08"),

            ("1.2 / 0.75", "preset_12"),

        ],

        [

            ("1:50", "size_50"),

            ("1:100", "size_100"),

            ("1:200", "size_200"),

        ],

        [

            ("1:500", "size_500"),

            ("1:1000", "size_1000"),

        ],

        [

            ("✏️ Свои размеры", "custom_size"),

        ],

        [

            ("⬅️ Назад", "settings"),

            ("🏠 Меню", "main"),

        ],

    ]


def format_rows():

    return [

        [

            ("№ X Y H", "fmt_ixyz"),

            ("№ X Y", "fmt_ixy"),

        ],

        [

            ("X Y H", "fmt_xyz"),

            ("X Y", "fmt_xy"),

        ],

        [

            ("📏 Единицы TXT", "txt_units"),

        ],

        [

            ("🏠 Меню", "main"),

        ],

    ]


def memory_rows(s):

    memory = load_memory(s["uid"])

    rows = []

    for slot in range(1, MEMORY_SLOTS + 1):

        if slot in memory:

            rows.append(

                [

                    (

                        f"💾 {slot}: {memory[slot]['name'][:35]}",

                        f"load_{slot}",

                    )

                ]

            )

    rows.extend(

        [

            [

                ("📤 Загрузить DXF / ZIP", "upload_dxf"),

            ],

            [

                ("⬅️ Превью", "preview"),

                ("🏠 Меню", "main"),

            ],

        ]

    )

    return rows


def done_rows(s):

    rows = []

    if has_underlay(s):

        rows.append(

            [

                ("💾 Сохранить подложку", "save_underlay"),

            ]

        )

    if not s.get("last_pdf"):

        rows.append(

            [

                ("🔄 Повторить создание PDF", "retry_pdf"),

            ]

        )

    rows.extend(

        [

            [

                ("📧 Email", "email"),

                ("📱 MAX", "max"),

            ],

            [

                ("⬅️ Вернуться к превью", "preview"),

            ],

            [

                ("📄 Новый файл", "reset"),

                ("🏠 Меню", "main"),

            ],

        ]

    )

    return rows


def back_rows(target="main"):

    return [

        [

            ("⬅️ Назад", target),

            ("🏠 Меню", "main"),

        ],

    ]


# ============================================================
# ЭКРАНЫ
# ============================================================

async def screen(context, s, name, text, rows):

    s["screen"] = name

    s["rev"] = uuid4().hex[:8]

    save_session(s)

    await context.bot.send_message(

        s["uid"],

        text,

        parse_mode=ParseMode.HTML,

        reply_markup=keyboard(s, rows),

    )


async def show_main(context, s):

    cfg = s["settings"]

    text = [

        "📐 <b>Геодезический помощник</b>",

        "",

        "TXT → DXF + PDF",

        "",

        f"Оси: {'X↔Y' if cfg['swap_xy'] else 'исходные'}",

        f"Единицы TXT: {cfg['txt_unit']}",

        f"Подпись: {LABEL_NAMES[cfg['label']]}",

        f"Режим: {'3D' if cfg['mode3d'] else '2D'}",

    ]

    if has_points(s):

        text.extend(

            [

                "",

                f"📄 {h(s.get('source_name', 'TXT'))}",

                f"📍 Точек: {s.get('count', 0)}",

            ]

        )

    if has_underlay(s):

        text.append(

            f"📂 {h(s.get('underlay_name', 'DXF'))}"

        )

    text.extend(

        [

            "",

            "Пришлите TXT или выберите действие.",

            "",

            "/resume — продолжить",

            "/settings — настройки",

            "/memory — подложки",

            "/list — список файлов",

            "/stop — остановить обработку",

            "/cancel — сбросить сессию",

        ]

    )

    await screen(

        context,

        s,

        "main",

        "\n".join(text),

        main_rows(s),

    )


async def show_settings(context, s):

    await screen(

        context,

        s,

        "settings",

        "⚙️ <b>Настройки оформления</b>\n\n"

        "Нажимайте на параметр для изменения.\n"

        "Настройки сохраняются автоматически.\n\n"

        "В режиме 2D исходная высота сохраняется "

        "в атрибуте H.",

        settings_rows(s),

    )


async def show_format(context, s):

    detected = s["detected"]

    sample = "\n".join(

        detected["sample"]

    )

    text = (

        f"📄 <b>{h(s['source_name'])}</b>\n\n"

        f"Строк: {detected['rows']}\n"

        f"Единицы: {s['settings']['txt_unit']}\n\n"

        f"<pre>{h(sample)}</pre>\n"

        f"Предполагаемый формат:\n"

        f"<b>{h(detected['suggestion'])}</b>\n\n"

        "Выберите структуру исходного TXT.\n"

        "Перестановка X/Y выполняется отдельно."

    )

    await screen(

        context,

        s,

        "format",

        text,

        format_rows(),

    )


async def show_statistics(context, s, stats=None):

    if not has_points(s):

        raise ValueError(
            "Сначала загрузите TXT."
        )

    if stats is None:

        stats = await run_job(

            "statistics",

            s,

            context,

        )

    sample = "\n".join(

        f"{pid} {x:.3f} {y:.3f} {z:.3f}"

        for pid, x, y, z in stats["sample"]

    )

    lines = [

        "📊 <b>Проверка точек</b>",

        "",

        f"Прочитано: {stats['count']}",

        f"Пропущено: {s.get('skipped', 0)}",

        "",

        "Координаты после преобразования, м:",

        f"<pre>{h(sample)}</pre>",

        "",

        f"X: {stats['xmin']:.3f} … {stats['xmax']:.3f}",

        f"Y: {stats['ymin']:.3f} … {stats['ymax']:.3f}",

        f"H: {stats['zmin']:.3f} … {stats['zmax']:.3f}",

        "",

        f"Повторных ID: {stats['duplicate_count']}",

        f"Повторных XY: {stats['repeated_xy']}",

        f"Возможных выбросов: {stats['outlier_count']}",

    ]

    if stats["duplicate_ids"]:

        lines.append(

            "Повторные номера: "

            + h(", ".join(stats["duplicate_ids"]))

        )

    if stats["outliers"]:

        lines.append(

            "Проверить точки: "

            + h(", ".join(stats["outliers"]))

        )

    if s.get("skipped_rows"):

        lines.append(

            "Пропущенные строки: "

            + ", ".join(

                str(v) for v in s["skipped_rows"]

            )

        )

    lines.append(

        "\nПодозрительные точки не удаляются."

    )

    rows = [

        [

            ("✅ Продолжить", "preview"),

        ],

        [

            ("🔄 Поменять X↔Y", "stats_swap"),

            ("📏 Единицы", "txt_units"),

        ],

        [

            ("📝 Изменить формат", "format"),

        ],

        [

            ("⚙️ Настройки", "settings"),

            ("🏠 Меню", "main"),

        ],

    ]

    await screen(

        context,

        s,

        "statistics",

        "\n".join(lines),

        rows,

    )


async def show_units(context, s, target):

    prefix = (

        "tu"

        if target == "txt"

        else "du"

    )

    rows = [

        [

            ("Метры", f"{prefix}_m"),

            ("Миллиметры", f"{prefix}_mm"),

        ],

        [

            ("Сантиметры", f"{prefix}_cm"),

        ],

        [

            ("🏠 Меню", "main"),

        ],

    ]

    await screen(

        context,

        s,

        f"{target}_units",

        f"📏 Выберите единицы {target.upper()}.",

        rows,

    )


async def show_report(context, s):

    r = s.get("report")

    if not r:

        await show_preview(context, s)

        return

    dx, dy = s["shift"]

    cx, cy = r["delta_center"]

    bins = r["bins"]

    lines = [

        "🔎 <b>Проверка совмещения</b>",

        "",

        f"Проверено точек: {r['checked']}",

        f"Сегментов: {r['segments']}",

        f"Единицы DXF: {s['dxf_unit']}",

        f"Поворот: {s['angle']:.6f}°",

        f"Сдвиг: <code>{dx:.3f} {dy:.3f}</code>",

        "",

        f"Минимум: {r['minimum']:.3f} м",

        f"Медиана: {r['median']:.3f} м",

        f"Среднее: {r['average']:.3f} м",

        f"90-й процентиль: {r['p90']:.3f} м",

        f"Максимум: {r['maximum']:.3f} м",

        f"Со сменой X/Y: {r['swapped']:.3f} м",

        "",

        f"До 0.10 м: {bins[0]}",

        f"0.10–0.50 м: {bins[1]}",

        f"0.50–1.00 м: {bins[2]}",

        f"1.00–5.00 м: {bins[3]}",

        f"Более 5 м: {bins[4]}",

    ]

    if r["ok"]:

        lines.append(

            "\n✅ Предварительное совмещение хорошее."

        )

    elif r["suggest_swap"]:

        lines.append(

            "\n⚠️ Рекомендуется поменять X↔Y."

        )

    else:

        lines.extend(

            [

                "\n⚠️ Точки удалены от геометрии.",

                "Приблизительный полный сдвиг по границам:",

                f"<code>{dx + cx:.3f} {dy + cy:.3f}</code>",

            ]

        )

    lines.extend(

        [

            "",

            f"Пропущено объектов: {r['skipped']}",

            f"Неподдерживаемых объектов: {r['unsupported']}",

            "",

            "Проверка близости не подтверждает "

            "идентичность систем координат.",

        ]

    )

    await screen(

        context,

        s,

        "report",

        "\n".join(lines),

        preview_rows(s),

    )


async def show_preview(context, s):

    if not has_points(s):

        raise ValueError(
            "Сначала загрузите TXT."
        )

    if has_underlay(s) and not s.get("dxf_unit"):

        await show_units(

            context,

            s,

            "dxf",

        )

        return

    wait = await context.bot.send_message(

        s["uid"],

        "⏳ Подготовка данных…\n"

        "/stop — остановить обработку",

    )

    png = None

    try:

        if has_underlay(s) and not s.get("report"):

            await wait.edit_text(

                "⏳ Этап 1/2. Проверка совмещения…\n"

                "/stop — остановить обработку"

            )

            s["report"] = await run_job(

                "check",

                s,

                context,

            )

            save_session(s)

        await wait.edit_text(

            "🖼 Создание предварительного просмотра…\n"

            "/stop — остановить обработку"

        )

        result = await run_job(

            "preview",

            s,

            context,

        )

        png = Path(result["path"])

        cfg = s["settings"]

        s["count"] = result["count"]

        lines = [

            "🗺 <b>Предварительный просмотр</b>",

            "",

            f"Точек: {result['count']}",

            f"Крест: {result['cross']:.3f} м",

            f"Текст: {result['height']:.3f} м",

            f"Подпись: {LABEL_NAMES[cfg['label']]}",

            f"Оси: {'X↔Y' if cfg['swap_xy'] else 'исходные'}",

            f"Режим: {'3D' if cfg['mode3d'] else '2D'}",

            f"Обработка: {result['profile']['name']}",

        ]

        report = s.get("report")

        if report and has_underlay(s):

            lines.extend(

                [

                    "",

                    f"📂 {h(s['underlay_name'])}",

                    f"Медиана: {report['median']:.3f} м",

                    (

                        "✅ Предварительное совмещение хорошее"

                        if report["ok"]

                        else "⚠️ Проверьте совмещение"

                    ),

                ]

            )

        if result["unresolved"]:

            lines.append(

                f"⚠️ Возможных пересечений подписей: "

                f"{result['unresolved']}"

            )

        if (

            result["labels"]

            > result["profile"]["labels"]

        ):

            lines.append(

                "На превью показана часть подписей. "

                "В DXF сохраняются все."

            )

        s["screen"] = "preview"

        s["rev"] = uuid4().hex[:8]

        save_session(s)

        with png.open("rb") as file:

            await context.bot.send_photo(

                s["uid"],

                file,

                caption="\n".join(lines),

                parse_mode=ParseMode.HTML,

                reply_markup=keyboard(

                    s,

                    preview_rows(s),

                ),

            )

    finally:

        if png:

            png.unlink(missing_ok=True)

        try:

            await wait.delete()

        except Exception:

            pass


# ============================================================
# ОТПРАВКА ГОТОВЫХ ФАЙЛОВ
# ============================================================

async def send_document(context, uid, path, caption=None):

    path = Path(path)

    if not path.is_file():

        raise ValueError(
            "Готовый файл недоступен."
        )

    if path.stat().st_size > 49 * MB:

        raise ValueError(

            f"Файл {path.name} слишком большой "

            "для стандартной отправки Telegram."

        )

    with path.open("rb") as file:

        await context.bot.send_document(

            uid,

            file,

            filename=path.name,

            caption=caption,

            parse_mode=ParseMode.HTML,

            read_timeout=150,

            write_timeout=150,

        )


async def show_done(context, s):

    await screen(

        context,

        s,

        "done",

        "✅ <b>Готово</b>\n\n"

        "Выберите дальнейшее действие.",

        done_rows(s),

    )


async def make_pdf(context, s):

    result = await run_job(

        "pdf",

        s,

        context,

    )

    s["last_pdf"] = result["path"]

    save_session(s)

    await send_document(

        context,

        s["uid"],

        result["path"],

    )


async def create_files(context, s):

    if not has_points(s):

        raise ValueError(
            "Сначала загрузите TXT."
        )

    uid = s["uid"]

    wait = await context.bot.send_message(

        uid,

        "⏳ Этап 1/2. Создаю DXF…\n"

        "/stop — остановить обработку",

    )

    try:

        result = await run_job(

            "dxf",

            s,

            context,

        )

        s["last_dxf"] = result["path"]

        s["last_pdf"] = None

        save_session(s)

        info = result["geometry"]

        lines = [

            "✅ <b>DXF сформирован</b>",

            "",

            f"Точек: {result['count']}",

            "Единицы: метры",

            (

                "Режим: 3D"

                if s["settings"]["mode3d"]

                else "Режим: 2D"

            ),

        ]

        if info["fallback"]:

            lines.append(

                f"Заменено полилиниями: {info['fallback']}"

            )

        if info["skipped"]:

            lines.append(

                f"⚠️ Пропущено объектов: {info['skipped']}"

            )

        if info["unsupported"]:

            lines.append(

                f"Неподдерживаемых объектов: "

                f"{info['unsupported']}"

            )

        if result["unresolved"]:

            lines.append(

                f"⚠️ Возможных пересечений подписей: "

                f"{result['unresolved']}"

            )

        if s.get("report") and not s["report"]["ok"]:

            lines.append(

                "⚠️ Создано с предупреждением о совмещении."

            )

        await send_document(

            context,

            uid,

            result["path"],

            "\n".join(lines),

        )

        await wait.edit_text(

            "✅ DXF отправлен.\n"

            "⏳ Этап 2/2. Создаю PDF…\n"

            "/stop — остановить обработку"

        )

        try:

            await make_pdf(context, s)

        except Exception as exc:

            logger.warning(

                "PDF error: %s",

                exc,

            )

            await context.bot.send_message(

                uid,

                "⚠️ PDF не удалось сформировать "

                "или отправить.\n"

                "DXF сохранён.\n\n"

                "Можно повторить создание PDF отдельно.",

            )

        await show_done(context, s)

    finally:

        try:

            await wait.delete()

        except Exception:

            pass


# ============================================================
# ЗАГРУЗКА ДОКУМЕНТОВ
# ============================================================

async def download_file(context, doc, path, limit):

    if doc.file_size and doc.file_size > limit:

        raise ValueError(

            f"Максимальный размер: {limit // MB} МБ."

        )

    if memory_info()["disk"] < MIN_FREE_DISK_MB:

        raise ValueError(
            "Недостаточно свободного места."
        )

    try:

        remote = await context.bot.get_file(

            doc.file_id

        )

        await remote.download_to_drive(

            custom_path=path,

            read_timeout=120,

        )

        if not 0 < path.stat().st_size <= limit:

            raise ValueError(
                "Недопустимый размер файла."
            )

    except Exception:

        path.unlink(missing_ok=True)

        raise


async def handle_document(update, context, s):

    doc = update.message.document

    name = doc.file_name or ""

    ext = Path(name).suffix.lower()

    uid = s["uid"]

    folder = user_dir(uid) / "in"

    if ext not in (".txt", ".dxf", ".zip"):

        raise ValueError(
            "Пришлите TXT, DXF или ZIP с DXF."
        )

    wait = await update.message.reply_text(

        "📥 Загружаю файл…"

    )

    try:

        if ext == ".txt":

            path = folder / (

                uuid4().hex[:10]

                + "_"

                + safe_name(name, ".txt")

            )

            await download_file(

                context,

                doc,

                path,

                MAX_TXT_SIZE,

            )

            candidate = new_session(uid)

            candidate["txt_path"] = str(path)

            candidate["source_name"] = Path(name).stem[:60]

            candidate["detected"] = await run_job(

                "detect",

                candidate,

                context,

            )

            s.clear()

            s.update(candidate)

            await show_format(context, s)

            return

        if not has_points(s):

            raise ValueError(
                "Сначала загрузите TXT."
            )

        if ext == ".zip":

            archive = folder / f"{uuid4().hex}.zip"

            try:

                await download_file(

                    context,

                    doc,

                    archive,

                    MAX_ZIP_SIZE,

                )

                candidate = dict(s)

                candidate["archive_path"] = str(archive)

                result = await run_job(

                    "zip",

                    candidate,

                    context,

                )

                path = Path(result["path"])

                underlay_name = result["name"]

            finally:

                archive.unlink(missing_ok=True)

        else:

            if doc.file_size and doc.file_size > 20 * MB:

                raise ValueError(

                    "Стандартный Telegram Bot API "

                    "не позволяет скачать этот DXF.\n\n"

                    "Упакуйте его в ZIP до 19 МБ.\n"

                    "Распакованный DXF допускается до 30 МБ."

                )

            path = folder / (

                uuid4().hex[:10]

                + "_"

                + safe_name(name, ".dxf")

            )

            await download_file(

                context,

                doc,

                path,

                min(MAX_DXF_SIZE, 20 * MB),

            )

            underlay_name = Path(name).stem[:40]

        await wait.edit_text(

            "📐 Проверяю структуру DXF…"

        )

        candidate = dict(s)

        candidate["underlay_path"] = str(path)

        info = await run_job(

            "inspect",

            candidate,

            context,

        )

        s["underlay_path"] = str(path)

        s["underlay_name"] = underlay_name

        s["dxf_unit"] = info["unit"]

        s["shift"] = [0.0, 0.0]

        s["angle"] = 0.0

        invalidate(s)

        save_session(s)

        if s["dxf_unit"]:

            await show_preview(context, s)

        else:

            await show_units(context, s, "dxf")

    finally:

        try:

            await wait.delete()

        except Exception:

            pass


# ============================================================
# ВВОД ТЕКСТА
# ============================================================

async def handle_text(update, context, s):

    text = update.message.text.strip()

    current = s["screen"]

    cfg = s["settings"]

    if current == "custom_size":

        cross, height = input_numbers(

            text,

            (2,),

        )

        if not 0.001 <= cross <= 100:

            raise ValueError(
                "Крест: от 0.001 до 100 м."
            )

        if not 0.001 <= height <= 50:

            raise ValueError(
                "Текст: от 0.001 до 50 м."
            )

        cfg["cross"] = cross

        cfg["height"] = height

        cfg["scale"] = "manual"

        save_settings(s)

        invalidate(s)

        save_session(s)

        if has_points(s):

            await show_preview(context, s)

        else:

            await show_settings(context, s)

        return

    if current == "shift":

        s["shift"] = input_numbers(

            text,

            (2,),

        )

        invalidate(s)

        save_session(s)

        await show_preview(context, s)

        return

    if current == "angle":

        angle = input_numbers(

            text,

            (1,),

        )[0]

        if abs(angle) > 3600:

            raise ValueError(
                "Недопустимый угол."
            )

        s["angle"] = angle

        invalidate(s)

        save_session(s)

        await show_preview(context, s)

        return

    if current == "control":

        values = input_numbers(

            text,

            (4, 8),

        )

        result = control_transform(values)

        s["pending_control"] = result

        await screen(

            context,

            s,

            "control_confirm",

            "🎯 <b>Параметры совмещения</b>\n\n"

            f"Угол: {result['angle']:.7f}°\n"

            f"X0: {result['shift'][0]:.4f} м\n"

            f"Y0: {result['shift'][1]:.4f} м\n"

            f"Остаток: {result['residual'] * 1000:.2f} мм\n\n"

            "Масштаб не изменяется.\n"

            "Не является независимой проверкой точности.",

            [

                [

                    ("✅ Применить", "control_apply"),

                    ("❌ Отмена", "preview"),

                ],

                [

                    ("🔄 Ввести повторно", "control"),

                ],

            ],

        )

        return

    if current == "email":

        try:

            address = validate_email(

                text,

                check_deliverability=False,

            ).normalized

        except EmailNotValidError:

            raise ValueError(
                "Некорректный Email."
            )

        paths = output_files(s)

        s["email_target"] = address

        await screen(

            context,

            s,

            "email_confirm",

            f"📧 Получатель: <b>{h(address)}</b>\n\n"

            + "\n".join(

                h(p.name) for p in paths

            ),

            [

                [

                    ("✅ Отправить", "email_send"),

                    ("❌ Отмена", "done"),

                ]

            ],

        )

        return

    if current == "max":

        if not re.fullmatch(r"[0-9]{1,20}", text):

            raise ValueError(
                "Введите числовой user_id MAX."
            )

        paths = output_files(s)

        result = await asyncio.to_thread(

            send_max,

            text,

            paths,

        )

        lines = ["📱 <b>Отправка MAX</b>", ""]

        for name, success in result:

            lines.append(

                ("✅ " if success else "❌ ")

                + h(name)

            )

        await screen(

            context,

            s,

            "done",

            "\n".join(lines),

            done_rows(s),

        )

        return

    await show_main(context, s)


# ============================================================
# СЛОТЫ ПОДЛОЖЕК
# ============================================================

async def save_slot(context, s, slot):

    if not has_underlay(s):

        raise ValueError(
            "Нет загруженной подложки."
        )

    if not 1 <= slot <= MEMORY_SLOTS:

        raise ValueError(
            "Некорректный слот."
        )

    uid = s["uid"]

    source = Path(s["underlay_path"])

    destination = (

        user_dir(uid)

        / "underlays"

        / f"slot{slot}.dxf"

    )

    if source.resolve() != destination.resolve():

        temp = destination.with_suffix(

            ".dxf.tmp"

        )

        await asyncio.to_thread(

            shutil.copy2,

            source,

            temp,

        )

        os.replace(temp, destination)

    memory = load_memory(uid)

    memory[slot] = {

        "file": str(destination),

        "name": s["underlay_name"],

        "units": s["dxf_unit"],

        "shift": s["shift"],

        "angle": s["angle"],

        "saved": datetime.now().isoformat(

            timespec="seconds"

        ),

    }

    save_memory(uid, memory)

    await screen(

        context,

        s,

        "done",

        f"💾 Подложка сохранена в слот {slot}.",

        done_rows(s),

    )


async def load_slot(context, s, slot):

    if not has_points(s):

        raise ValueError(
            "Сначала загрузите TXT."
        )

    memory = load_memory(s["uid"])

    if slot not in memory:

        raise ValueError(
            "Слот недоступен."
        )

    item = memory[slot]

    s["underlay_path"] = item["file"]

    s["underlay_name"] = item["name"]

    s["dxf_unit"] = item.get("units")

    s["shift"] = item.get(

        "shift",

        [0.0, 0.0],

    )

    s["angle"] = item.get(

        "angle",

        0.0,

    )

    invalidate(s)

    if s["dxf_unit"] not in UNIT_SCALE:

        info = await run_job(

            "inspect",

            s,

            context,

        )

        s["dxf_unit"] = info["unit"]

    save_session(s)

    await show_preview(context, s)


# ============================================================
# ОБРАБОТКА КНОПОК
# ============================================================

def cycle(value, options):

    options = list(options)

    try:

        index = options.index(value)

    except ValueError:

        index = -1

    return options[

        (index + 1) % len(options)

    ]


async def handle_action(action, context, s):

    cfg = s["settings"]

    uid = s["uid"]

    if action == "main":

        await show_main(context, s)

    elif action == "upload":

        await screen(

            context,

            s,

            "upload",

            "📥 Пришлите TXT документом.",

            back_rows(),

        )

    elif action == "reset":

        await screen(

            context,

            s,

            "reset",

            "Начать работу с новым файлом?\n\n"

            "Настройки и подложки сохранятся.",

            [

                [

                    ("✅ Да", "reset_confirm"),

                    (

                        "❌ Отмена",

                        "preview"

                        if has_points(s)

                        else "main",

                    ),

                ]

            ],

        )

    elif action == "reset_confirm":

        s.clear()

        s.update(new_session(uid))

        await show_main(context, s)

    elif action == "format":

        await show_format(context, s)

    elif action.startswith("fmt_"):

        mode = action[4:]

        if mode not in (

            "ixyz",

            "ixy",

            "xyz",

            "xy",

        ):

            raise ValueError(
                "Неверный формат."
            )

        s["format"] = mode

        result = await run_job(

            "parse",

            s,

            context,

        )

        s["points_path"] = result["path"]

        s["count"] = result["stats"]["count"]

        s["skipped"] = result["skipped"]

        s["skipped_rows"] = result["skipped_rows"]

        invalidate(s)

        await show_statistics(

            context,

            s,

            result["stats"],

        )

    elif action == "statistics":

        await show_statistics(context, s)

    elif action == "settings":

        await show_settings(context, s)

    elif action == "defaults":

        s["settings"] = DEFAULT_SETTINGS.copy()

        save_settings(s)

        invalidate(s)

        await show_settings(context, s)

    elif action.startswith("cycle_"):

        key = action[6:]

        options = {

            "label": LABEL_NAMES,

            "symbol": SYMBOL_NAMES,

            "point_color": COLOR_NAMES,

            "text_color": COLOR_NAMES,

            "project_color": COLOR_NAMES,

        }

        if key not in options:

            raise ValueError(
                "Неизвестная настройка."
            )

        cfg[key] = cycle(

            cfg[key],

            options[key],

        )

        save_settings(s)

        invalidate(s)

        await show_settings(context, s)

    elif action == "toggle_overlap":

        cfg["avoid_overlap"] = not cfg["avoid_overlap"]

        save_settings(s)

        invalidate(s)

        await show_settings(context, s)

    elif action == "toggle_3d":

        cfg["mode3d"] = not cfg["mode3d"]

        save_settings(s)

        invalidate(s)

        await show_settings(context, s)

    elif action == "precision":

        cfg["precision"] = cycle(

            cfg["precision"],

            [0, 1, 2, 3, 4],

        )

        save_settings(s)

        invalidate(s)

        await show_settings(context, s)

    elif action in (

        "swap",

        "settings_swap",

        "stats_swap",

    ):

        cfg["swap_xy"] = not cfg["swap_xy"]

        save_settings(s)

        invalidate(s)

        save_session(s)

        if action == "settings_swap":

            await show_settings(context, s)

        elif action == "stats_swap":

            await show_statistics(context, s)

        else:

            await show_preview(context, s)

    elif action == "sizes":

        await screen(

            context,

            s,

            "sizes",

            "📐 <b>Размеры оформления</b>\n\n"

            "Крест / высота текста в метрах.\n\n"

            "Для масштаба используется крест 4 мм "

            "и текст 2.5 мм на бумаге.\n\n"

            "Масштаб относится к оформлению модели, "

            "а не к масштабу печати PDF.",

            sizes_rows(),

        )

    elif action.startswith("size_"):

        value = action[5:]

        if value not in (

            "auto",

            "50",

            "100",

            "200",

            "500",

            "1000",

        ):

            raise ValueError(
                "Неверный масштаб."
            )

        cfg["scale"] = value

        save_settings(s)

        invalidate(s)

        save_session(s)

        if has_points(s):

            await show_preview(context, s)

        else:

            await show_settings(context, s)

    elif action.startswith("preset_"):

        presets = {

            "preset_04": (0.4, 0.3),

            "preset_06": (0.6, 0.4),

            "preset_08": (0.8, 0.5),

            "preset_12": (1.2, 0.75),

        }

        if action not in presets:

            raise ValueError(
                "Неверный размер."
            )

        cfg["cross"], cfg["height"] = presets[action]

        cfg["scale"] = "manual"

        save_settings(s)

        invalidate(s)

        save_session(s)

        if has_points(s):

            await show_preview(context, s)

        else:

            await show_settings(context, s)

    elif action == "custom_size":

        await screen(

            context,

            s,

            "custom_size",

            "✏️ Введите крест и высоту текста в метрах.\n\n"

            "Пример: <code>0.55 0.35</code>",

            back_rows("sizes"),

        )

    elif action == "txt_units":

        s["unit_return"] = s["screen"]

        await show_units(context, s, "txt")

    elif action.startswith("tu_"):

        unit = action[3:]

        if unit not in ("m", "cm", "mm"):

            raise ValueError(
                "Некорректные единицы."
            )

        cfg["txt_unit"] = unit

        save_settings(s)

        invalidate(s)

        save_session(s)

        if s.get("unit_return") == "format":

            await show_format(context, s)

        elif has_points(s):

            await show_statistics(context, s)

        else:

            await show_settings(context, s)

    elif action == "dxf_units":

        await show_units(context, s, "dxf")

    elif action.startswith("du_"):

        code = action[3:]

        if code not in ("m", "cm", "mm"):

            raise ValueError(
                "Некорректные единицы."
            )

        s["dxf_unit"] = code

        invalidate(s)

        save_session(s)

        await show_preview(context, s)

    elif action == "preview":

        await show_preview(context, s)

    elif action == "zoom":

        cfg["zoom"] = not cfg["zoom"]

        save_settings(s)

        await show_preview(context, s)

    elif action == "report":

        await show_report(context, s)

    elif action == "recheck":

        s.pop("report", None)

        await show_preview(context, s)

    elif action == "underlay":

        await screen(

            context,

            s,

            "underlay",

            "📂 <b>Проектная подложка</b>\n\n"

            "Выберите сохранённую подложку "

            "или загрузите новый DXF.",

            memory_rows(s),

        )

    elif action == "upload_dxf":

        await screen(

            context,

            s,

            "upload_dxf",

            "📤 Пришлите DXF или ZIP с одним DXF.\n\n"

            "DXF напрямую — до 20 МБ.\n"

            "ZIP — до 19 МБ.\n"

            "DXF после распаковки — до 30 МБ.",

            back_rows("underlay"),

        )

    elif action == "remove":

        remove_underlay(s)

        save_session(s)

        await show_preview(context, s)

    elif action == "shift":

        dx, dy = s["shift"]

        await screen(

            context,

            s,

            "shift",

            "✏️ <b>Полный сдвиг подложки</b>\n\n"

            f"Сейчас: <code>{dx:.3f} {dy:.3f}</code>\n\n"

            "Введите X0 Y0 в метрах AutoCAD.\n"

            "Предыдущий сдвиг заменяется новым.\n\n"

            "Пример: <code>615000 1234000</code>",

            back_rows("preview"),

        )

    elif action == "angle":

        await screen(

            context,

            s,

            "angle",

            "🔃 <b>Поворот подложки</b>\n\n"

            "Введите полный угол в градусах.\n"

            "Положительный — против часовой стрелки.\n"

            "Центр поворота — начало координат DXF.\n"

            "Сдвиг применяется после поворота.\n\n"

            "Пример: <code>35.25</code>",

            back_rows("preview"),

        )

    elif action == "control":

        await screen(

            context,

            s,

            "control",

            "🎯 <b>Совмещение по контрольным точкам</b>\n\n"

            "Все значения в метрах AutoCAD.\n"

            "Исходные координаты DXF — без предыдущего "

            "поворота и сдвига.\n\n"

            "<b>Одна точка — сдвиг:</b>\n"

            "<code>Xд Yд Xц Yц</code>\n\n"

            "<b>Две точки — сдвиг и поворот:</b>\n"

            "<code>Xд1 Yд1 Xц1 Yц1\n"

            "Xд2 Yд2 Xц2 Yц2</code>\n\n"

            "д — исходная подложка.\n"

            "ц — целевое положение.\n\n"

            "Преобразование полностью заменяет старое.",

            back_rows("preview"),

        )

    elif action == "control_apply":

        pending = s.pop(

            "pending_control",

            None,

        )

        if not pending:

            raise ValueError(
                "Нет рассчитанных параметров."
            )

        s["shift"] = pending["shift"]

        s["angle"] = pending["angle"]

        invalidate(s)

        save_session(s)

        await show_preview(context, s)

    elif action == "create":

        r = s.get("report")

        if has_underlay(s) and (

            not r

            or not r["ok"]

            or r["skipped"] > 0

        ):

            await screen(

                context,

                s,

                "create_confirm",

                "⚠️ Есть предупреждение о совмещении "

                "или пропущенной геометрии.\n\n"

                "Создать файлы как есть?",

                [

                    [

                        ("✅ Создать", "create_force"),

                        ("⬅️ Назад", "preview"),

                    ]

                ],

            )

        else:

            await create_files(context, s)

    elif action == "create_force":

        await create_files(context, s)

    elif action == "retry_pdf":

        await make_pdf(context, s)

        await show_done(context, s)

    elif action == "done":

        await show_done(context, s)

    elif action == "memory":

        await show_memory(context, s)

    elif action.startswith("load_"):

        slot = int(action.split("_")[1])

        await load_slot(context, s, slot)

    elif action == "save_underlay":

        memory = load_memory(uid)

        rows = []

        for slot in range(1, MEMORY_SLOTS + 1):

            title = (

                memory[slot]["name"][:30]

                if slot in memory

                else "Свободно"

            )

            rows.append(

                [

                    (

                        f"{slot}: {title}",

                        f"save_{slot}",

                    )

                ]

            )

        rows.append(

            [

                ("⬅️ Назад", "done"),

            ]

        )

        await screen(

            context,

            s,

            "save_underlay",

            "💾 Выберите слот.\n"

            "Занятый слот будет заменён.",

            rows,

        )

    elif action.startswith("save_"):

        slot = int(action.split("_")[1])

        await save_slot(context, s, slot)

    elif action == "email":

        output_files(s)

        if not SMTP_HOST:

            raise ValueError(
                "SMTP не настроен."
            )

        await screen(

            context,

            s,

            "email",

            "📧 Введите адрес электронной почты.",

            back_rows("done"),

        )

    elif action == "email_send":

        address = s.get("email_target")

        if not address:

            raise ValueError(
                "Получатель не указан."
            )

        if time.time() - s.get("last_email", 0) < 30:

            raise ValueError(
                "Подождите 30 секунд между отправками."
            )

        s["last_email"] = time.time()

        save_session(s)

        await asyncio.to_thread(

            send_email,

            address,

            output_files(s),

        )

        s.pop("email_target", None)

        await screen(

            context,

            s,

            "done",

            f"✅ Почтовый сервер принял сообщение.\n"

            f"Получатель: {h(address)}",

            done_rows(s),

        )

    elif action == "max":

        output_files(s)

        if not MAX_BOT_TOKEN:

            raise ValueError(
                "MAX не настроен."
            )

        await screen(

            context,

            s,

            "max",

            "📱 Введите числовой user_id MAX.",

            back_rows("done"),

        )

    else:

        await show_main(context, s)


# ============================================================
# КОМАНДЫ TELEGRAM
# ============================================================

async def show_memory(context, s):

    memory = load_memory(s["uid"])

    lines = [

        "💾 <b>Память подложек</b>",

        "",

    ]

    for slot in range(1, MEMORY_SLOTS + 1):

        if slot in memory:

            item = memory[slot]

            lines.append(

                f"{slot}. {h(item['name'])} "

                f"({h(item.get('saved', '')[:10])})"

            )

        else:

            lines.append(

                f"{slot}. Свободно"

            )

    await screen(

        context,

        s,

        "memory",

        "\n".join(lines),

        (

            memory_rows(s)

            if has_points(s)

            else main_rows(s)

        ),

    )


async def show_list(context, s):

    folder = user_dir(s["uid"]) / "out"

    files = sorted(

        [

            p for p in folder.iterdir()

            if p.is_file()

            and p.suffix.lower() in (".pdf", ".dxf")

        ],

        key=lambda p: p.stat().st_mtime,

        reverse=True,

    )[:20]

    if files:

        text = (

            "📁 <b>Последние файлы</b>\n\n"

            + "\n".join(

                f"• <code>{h(p.name)}</code>"

                for p in files

            )

        )

    else:

        text = "Готовых файлов пока нет."

    await screen(

        context,

        s,

        "list",

        text,

        main_rows(s),

    )


async def resume(context, s):

    if s["screen"] == "format" and s.get("txt_path"):

        await show_format(context, s)

    elif s["screen"] == "done" and s.get("last_dxf"):

        await show_done(context, s)

    elif s["screen"] == "settings":

        await show_settings(context, s)

    elif has_points(s):

        await show_preview(context, s)

    else:

        await show_main(context, s)


async def handle_command(update, context, s):

    command = (

        update.message.text

        .split()[0]

        .split("@")[0]

        .lower()

    )

    if command == "/start":

        await show_main(context, s)

    elif command == "/resume":

        await resume(context, s)

    elif command == "/settings":

        await show_settings(context, s)

    elif command == "/memory":

        await show_memory(context, s)

    elif command == "/list":

        await show_list(context, s)

    elif command == "/cancel":

        uid = s["uid"]

        s.clear()

        s.update(new_session(uid))

        await screen(

            context,

            s,

            "main",

            "Сессия сброшена.\n"

            "Настройки и подложки сохранены.",

            main_rows(s),

        )


# ============================================================
# ДИАГНОСТИКА
# ============================================================

async def cmd_status(update, context):

    if update.effective_chat.type != "private":

        return

    uid = update.effective_user.id

    if not ADMIN_ID or uid != ADMIN_ID:

        await update.message.reply_text(

            "⛔ Команда доступна только администратору."

        )

        return

    info = memory_info()

    lines = [

        "🖥 СОСТОЯНИЕ СЕРВЕРА",

        "",

        "💾 Оперативная память",

        f"Источник: {info['source']}",

        f"Используется: {info['used']} МБ",

        f"Лимит: {info['limit']} МБ",

        f"Основной бот: {info['main']} МБ",

        f"Лимит обработки: {WORKER_RAM_MB} МБ",

        "",

        "📂 Хранилище",

        f"Свободно: {info['disk']} МБ",

        "",

        "⏳ Обработка",

        f"В очереди: {len(WAITING_USERS)}",

        f"Активных заданий: {int(ACTIVE_USER is not None)}",

        f"Всего операций: {JOB_COUNT}",

        f"Ошибок: {JOB_ERRORS}",

    ]

    if LAST_JOB:

        lines.extend(

            [

                "",

                "📊 Последняя операция",

                f"Тип: {LAST_JOB['action']}",

                f"Измеренный пик RAM: {LAST_JOB['peak']} МБ",

                f"Время: {LAST_JOB['duration']} сек.",

                (

                    "✅ Успешно"

                    if LAST_JOB["success"]

                    else "⚠️ Ошибка"

                ),

            ]

        )

    if info["source"] == "Процессы текущего бота":

        lines.extend(

            [

                "",

                "⚠️ Общая память второго бота недоступна.",

            ]

        )

    await update.message.reply_text(

        "\n".join(lines)

    )


async def cmd_stop(update, context):

    if update.effective_chat.type != "private":

        return

    uid = update.effective_user.id

    waiting = any(

        ticket["uid"] == uid

        for ticket in WAITING_USERS

    )

    if uid == ACTIVE_USER or waiting:

        CANCELLED.add(uid)

        await update.message.reply_text(

            "⏹ Запрошена остановка обработки."

        )

    else:

        await update.message.reply_text(

            "У вас нет активных заданий."

        )


# ============================================================
# ДИСПЕТЧЕР СООБЩЕНИЙ
# ============================================================

async def dispatch(update, context):

    user = update.effective_user

    chat = update.effective_chat

    if not user or not chat:

        return

    uid = user.id

    query = update.callback_query

    if chat.type != "private":

        if query:

            await query.answer(

                "Используйте личные сообщения.",

                show_alert=True,

            )

        return

    if ALLOWED_USERS and uid not in ALLOWED_USERS:

        if query:

            await query.answer(

                "Нет доступа.",

                show_alert=True,

            )

        elif update.message:

            await update.message.reply_text(

                "⛔ Доступ ограничен."

            )

        return

    lock = USER_LOCKS.setdefault(

        uid,

        asyncio.Lock(),

    )

    if lock.locked():

        if query:

            await query.answer(

                "⏳ Предыдущая операция выполняется."

            )

        elif update.message:

            await update.message.reply_text(

                "⏳ Дождитесь завершения операции.\n"

                "/stop — остановить обработку."

            )

        return

    async with lock:

        s = load_session(uid)

        try:

            if query:

                data = query.data or ""

                if ":" not in data:

                    await query.answer(

                        "Кнопка устарела.",

                        show_alert=True,

                    )

                    return

                rev, action = data.split(":", 1)

                if rev != s.get("rev"):

                    await query.answer(

                        "Это старое меню. "

                        "Используйте последнее сообщение.",

                        show_alert=True,

                    )

                    return

                await query.answer()

                await handle_action(

                    action,

                    context,

                    s,

                )

            elif update.message.document:

                await handle_document(

                    update,

                    context,

                    s,

                )

            elif update.message.text:

                if update.message.text.startswith("/"):

                    await handle_command(

                        update,

                        context,

                        s,

                    )

                else:

                    await handle_text(

                        update,

                        context,

                        s,

                    )

        except ValueError as exc:

            logger.warning(

                "User operation error: %s",

                exc,

            )

            saved = load_session(uid)

            rows = []

            if has_points(saved):

                rows.append(

                    [

                        ("🔄 Повторить превью", "preview"),

                        ("📂 Подложка", "underlay"),

                    ]

                )

            if has_underlay(saved):

                rows.append(

                    [

                        ("❌ Убрать подложку", "remove"),

                    ]

                )

            if saved.get("last_dxf"):

                rows.append(

                    [

                        ("📁 Результат", "done"),

                    ]

                )

            rows.append(

                [

                    ("🏠 Главное меню", "main"),

                ]

            )

            await context.bot.send_message(

                uid,

                f"⚠️ {h(str(exc)[:700])}\n\n"

                "Исправьте данные или выберите действие.",

                parse_mode=ParseMode.HTML,

                reply_markup=keyboard(

                    saved,

                    rows,

                ),

            )

        except Exception:

            logger.exception(

                "Unhandled Telegram operation error"

            )

            saved = load_session(uid)

            await context.bot.send_message(

                uid,

                "⚠️ Не удалось выполнить операцию.\n\n"

                "Используйте /resume для продолжения "

                "или /start для возврата в меню.",

                reply_markup=keyboard(

                    saved,

                    main_rows(saved),

                ),

            )


# ============================================================
# АВТОМАТИЧЕСКАЯ ОЧИСТКА
# ============================================================

def cleanup_user(uid):

    folder = user_dir(uid)

    now = time.time()

    session_path = folder / "session.json"

    s = read_json(

        session_path,

        {},

    )

    active = set()

    if (

        now - s.get("updated", 0)

        <= SESSION_DAYS * 86400

    ):

        for key in (

            "txt_path",

            "points_path",

            "underlay_path",

            "last_dxf",

            "last_pdf",

        ):

            value = s.get(key)

            if value:

                active.add(

                    Path(value).resolve()

                )

    else:

        session_path.unlink(

            missing_ok=True

        )

    rules = {

        "temp": 3600,

        "in": 86400,

        "out": OUTPUT_DAYS * 86400,

    }

    for name, lifetime in rules.items():

        for path in (folder / name).iterdir():

            try:

                if not path.is_file():

                    continue

                if path.resolve() in active:

                    continue

                if (

                    now - path.stat().st_mtime

                    > lifetime

                ):

                    path.unlink(

                        missing_ok=True

                    )

            except OSError:

                logger.warning(

                    "Cleanup failed: %s",

                    path.name,

                )


async def cleanup_loop():

    while True:

        try:

            for folder in WORK_DIR.glob("user_*"):

                if not folder.is_dir():

                    continue

                try:

                    uid = int(

                        folder.name.split("_", 1)[1]

                    )

                except ValueError:

                    continue

                lock = USER_LOCKS.setdefault(

                    uid,

                    asyncio.Lock(),

                )

                if lock.locked():

                    continue

                async with lock:

                    await asyncio.to_thread(

                        cleanup_user,

                        uid,

                    )

        except asyncio.CancelledError:

            raise

        except Exception:

            logger.exception(

                "Background cleanup error"

            )

        await asyncio.sleep(3600)


# ============================================================
# ЗАПУСК TELEGRAM
# ============================================================

async def post_init(application):

    application.bot_data["cleanup_task"] = (

        asyncio.create_task(

            cleanup_loop()

        )

    )

    await application.bot.set_my_commands(

        [

            ("start", "Главное меню"),

            ("resume", "Продолжить работу"),

            ("settings", "Настройки"),

            ("memory", "Память подложек"),

            ("list", "Готовые файлы"),

            ("stop", "Остановить обработку"),

            ("cancel", "Сбросить сессию"),

        ]

    )

    info = memory_info()

    logger.info(

        "Bot started. RAM %.1f MB. Source: %s",

        info["used"],

        info["source"],

    )


async def post_shutdown(application):

    task = application.bot_data.get(

        "cleanup_task"

    )

    if task:

        task.cancel()

        try:

            await task

        except asyncio.CancelledError:

            pass


async def on_error(update, context):

    logger.error(

        "Telegram application error",

        exc_info=context.error,

    )


def main():

    if not BOT_TOKEN:

        raise SystemExit(

            "Не задана переменная BOT_TOKEN."

        )

    if not (

        0 < START_RAM_MB

        < STOP_RAM_MB

        < TOTAL_RAM_MB

    ):

        raise SystemExit(

            "Некорректная конфигурация RAM."

        )

    application = (

        Application.builder()

        .token(BOT_TOKEN)

        .concurrent_updates(12)

        .post_init(post_init)

        .post_shutdown(post_shutdown)

        .build()

    )

    application.add_handler(

        CommandHandler(

            "status",

            cmd_status,

        )

    )

    application.add_handler(

        CommandHandler(

            "stop",

            cmd_stop,

        )

    )

    application.add_handler(

        CommandHandler(

            [

                "start",

                "resume",

                "settings",

                "memory",

                "list",

                "cancel",

            ],

            dispatch,

        )

    )

    application.add_handler(

        CallbackQueryHandler(dispatch)

    )

    application.add_handler(

        MessageHandler(

            filters.Document.ALL,

            dispatch,

        )

    )

    application.add_handler(

        MessageHandler(

            filters.TEXT & ~filters.COMMAND,

            dispatch,

        )

    )

    application.add_error_handler(

        on_error

    )

    logger.info(

        "GEO BOT 3.0 | Python %s | Worker RAM %s MB",

        sys.version.split()[0],

        WORKER_RAM_MB,

    )

    application.run_polling(

        allowed_updates=[

            "message",

            "callback_query",

        ],

        drop_pending_updates=False,

    )


if __name__ == "__main__":

    if IS_WORKER:

        worker_main()

    else:

        main()
