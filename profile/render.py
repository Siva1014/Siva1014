#!/usr/bin/env python3
"""
Animated GitHub Profile README SVG Generator for Sivakumar (Siva / Siva1014).

Generates all animated SVG cards into profile/cards/ using only:
- Pure SVG + inline CSS keyframes + SMIL (GitHub image-sandbox compatible, no JS)
- Subsetted Bricolage Grotesque (500/700/800) & Fragment Mono (400) embedded as base64 WOFF
- Exact text widths measured from font hmtx tables
- Simple Icons paths from profile/icons.json
- Live GitHub GraphQL API (with GITHUB_TOKEN), public GitHub REST/calendar fallback,
  scraped achievements, real avatar mosaic sampling, and clearly labelled sample fallback
- Reduced-motion support (@media prefers-reduced-motion: reduce) and STATIC=1 mode
"""

from __future__ import annotations

import base64
import datetime as dt
import html
import io
import json
import math
import os
import re
import sys
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple

from fontTools import subset as ft_subset
from fontTools.ttLib import TTFont
from PIL import Image, ImageDraw

# ---------------------------------------------------------------------------
# Paths & Runtime Flags
# ---------------------------------------------------------------------------
ROOT_DIR = Path(__file__).resolve().parent.parent
PROFILE_DIR = Path(__file__).resolve().parent
FONTS_DIR = PROFILE_DIR / "fonts"
ICONS_PATH = PROFILE_DIR / "icons.json"
CONFIG_PATH = PROFILE_DIR / "config.json"
CARDS_DIR = PROFILE_DIR / "cards"

STATIC_MODE = os.environ.get("STATIC", "0").strip().lower() in ("1", "true", "yes")
GITHUB_TOKEN = os.environ.get("GITHUB_TOKEN", "").strip()
OFFLINE_SAMPLE = os.environ.get("USE_SAMPLE", "0").strip().lower() in ("1", "true", "yes")

# ---------------------------------------------------------------------------
# Strict Visual Design System (No purple or cyan neon anywhere)
# ---------------------------------------------------------------------------
BG_CARD = "#0F1012"
BG_SURFACE = "#15171B"
BG_ELEVATED = "#1B1E23"
BORDER_CARD = "#26292E"
BORDER_SUBTLE = "#2F333B"
TEXT_PRIMARY = "#F3EEE6"
TEXT_MUTED = "#A29C94"
TEXT_DARK = "#0F1012"
TEXT_DARK_MUTED = "#282420"

ACCENT_TANGERINE = "#FF8A3D"
ACCENT_BUTTER = "#FFD45C"
ACCENT_SAGE = "#8FD694"
ACCENT_BLUSH = "#FF9EB1"
ACCENT_APRICOT = "#F4B886"

HEAT_SCALE = [
    "#1C1E22",  # 0
    "#2E4429",  # 1
    "#4C7A38",  # 2
    "#8FD694",  # 3
    "#FFD45C",  # 4
    "#FF8A3D",  # 5
]

LANG_PALETTE = [
    "#FF8A3D",
    "#FFD45C",
    "#8FD694",
    "#FF9EB1",
    "#F4B886",
    "#D97B54",
    "#B6C48E",
]

CARD_RADIUS = 18
W_FULL = 1280
W_HALF = 630

# ---------------------------------------------------------------------------
# Helpers: XML escaping, formatting, colors
# ---------------------------------------------------------------------------

def esc(value: Any) -> str:
    """Escape XML special characters including every &."""
    return html.escape(str(value), quote=True)


def fnum(val: float, digits: int = 2) -> str:
    """Compact float formatter for clean SVG attributes."""
    s = f"{val:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("", "-0") else s


def fmt_int(n: int) -> str:
    return f"{int(n):,}"


def fmt_bytes(b: int) -> str:
    if b >= 1_000_000:
        return f"{b / 1_000_000:.1f} MB"
    if b >= 1_000:
        return f"{b / 1_000:.1f} KB"
    return f"{b} B"


def hex_to_rgb(h: str) -> Tuple[int, int, int]:
    h = h.lstrip("#")
    if len(h) == 3:
        h = "".join(c * 2 for c in h)
    return int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16)


def rgb_to_hex(r: int, g: int, b: int) -> str:
    return f"#{max(0, min(255, int(round(r)))):02X}{max(0, min(255, int(round(g)))):02X}{max(0, min(255, int(round(b)))):02X}"


def rel_luminance(hex_color: str) -> float:
    r, g, b = [c / 255.0 for c in hex_to_rgb(hex_color)]
    def lin(c: float) -> float:
        return c / 12.92 if c <= 0.03928 else ((c + 0.055) / 1.055) ** 2.4
    return 0.2126 * lin(r) + 0.7152 * lin(g) + 0.0722 * lin(b)


def darken_hex(hex_color: str, factor: float = 0.72) -> str:
    r, g, b = hex_to_rgb(hex_color)
    return rgb_to_hex(r * factor, g * factor, b * factor)


def lighten_hex(hex_color: str, amount: float = 0.22) -> str:
    r, g, b = hex_to_rgb(hex_color)
    return rgb_to_hex(r + (255 - r) * amount, g + (255 - g) * amount, b + (255 - b) * amount)


def lerp_hex(c1: str, c2: str, t: float) -> str:
    t = max(0.0, min(1.0, t))
    r1, g1, b1 = hex_to_rgb(c1)
    r2, g2, b2 = hex_to_rgb(c2)
    return rgb_to_hex(r1 + (r2 - r1) * t, g1 + (g2 - g1) * t, b1 + (b2 - b1) * t)


def brand_color_on_cream(hex_color: str) -> str:
    """Darken very light brand colours and avoid purple/cyan neon on glossy cream 3D balls."""
    c = "#" + hex_color.lstrip("#")
    # Avoid purple/cyan neon brand defaults (e.g. CSS3 #663399, Vite #9135FF/#646CFF, React #61DAFB)
    overrides = {
        "#663399": "#1F5FA8",  # Classic CSS3 deep blue instead of rebeccapurple
        "#9135FF": "#D98A00",  # Vite lightning-bolt warm gold instead of purple neon
        "#646CFF": "#D98A00",  # Vite legacy purple -> warm gold
        "#61DAFB": "#087EA4",  # Official react.dev light-surface deep blue instead of cyan neon
    }
    c = overrides.get(c.upper(), c)
    lum = rel_luminance(c)
    if lum > 0.72:
        return darken_hex(c, 0.48)
    if lum > 0.56:
        return darken_hex(c, 0.64)
    if lum > 0.42:
        return darken_hex(c, 0.80)
    return c


def parse_iso_date(s: str) -> dt.date:
    return dt.date.fromisoformat(s[:10])


def fmt_date_short(d: dt.date, with_year: bool = False) -> str:
    if with_year:
        return d.strftime("%b %d, %Y").replace(" 0", " ")
    return d.strftime("%b %d").replace(" 0", " ")


# ---------------------------------------------------------------------------
# Font Engine: Exact hmtx width measurement + per-card WOFF subsetting
# ---------------------------------------------------------------------------

FONT_SPECS = {
    "b500": {
        "file": "bricolage-grotesque-latin-500-normal.woff",
        "family": "Bricolage Grotesque",
        "weight": "500",
        "fallback": "sans-serif",
    },
    "b700": {
        "file": "bricolage-grotesque-latin-700-normal.woff",
        "family": "Bricolage Grotesque",
        "weight": "700",
        "fallback": "sans-serif",
    },
    "b800": {
        "file": "bricolage-grotesque-latin-800-normal.woff",
        "family": "Bricolage Grotesque",
        "weight": "800",
        "fallback": "sans-serif",
    },
    "mono": {
        "file": "fragment-mono-latin-400-normal.woff",
        "family": "Fragment Mono",
        "weight": "400",
        "fallback": "monospace",
    },
}


class FontEngine:
    """Loads @fontsource WOFF fonts, measures exact hmtx advance widths, and subsets per card."""

    def __init__(self, fonts_dir: Path) -> None:
        self.fonts_dir = fonts_dir
        self._paths: Dict[str, Path] = {}
        self._upm: Dict[str, int] = {}
        self._cmap: Dict[str, Dict[int, str]] = {}
        self._hmtx: Dict[str, Dict[str, Tuple[int, int]]] = {}
        self._subset_cache: Dict[Tuple[str, str], str] = {}

        for key, spec in FONT_SPECS.items():
            path = fonts_dir / spec["file"]
            if not path.exists():
                raise FileNotFoundError(f"Missing required font file: {path}")
            self._paths[key] = path
            tt = TTFont(str(path))
            self._upm[key] = int(tt["head"].unitsPerEm)
            self._cmap[key] = tt.getBestCmap() or {}
            self._hmtx[key] = dict(tt["hmtx"].metrics)
            tt.close()

    def measure(self, text: str, font_key: str, size: float, letter_spacing: float = 0.0) -> float:
        if not text:
            return 0.0
        upm = self._upm[font_key]
        cmap = self._cmap[font_key]
        hmtx = self._hmtx[font_key]
        total_units = 0.0
        for ch in text:
            gname = cmap.get(ord(ch))
            if gname and gname in hmtx:
                total_units += hmtx[gname][0]
            else:
                total_units += upm * 0.56
        width = (total_units / upm) * size
        if len(text) > 1 and letter_spacing:
            width += (len(text) - 1) * letter_spacing
        return width

    def wrap(self, text: str, font_key: str, size: float, max_width: float, max_lines: int = 3) -> List[str]:
        words = text.split()
        if not words:
            return [""]
        lines: List[str] = []
        current = words[0]
        for w in words[1:]:
            candidate = f"{current} {w}"
            if self.measure(candidate, font_key, size) <= max_width:
                current = candidate
            else:
                lines.append(current)
                current = w
                if len(lines) == max_lines - 1:
                    break
        # Collect remaining words if stopped early
        used_words = sum(len(ln.split()) for ln in lines) + len(current.split())
        if used_words < len(words):
            rem = " ".join([current] + words[used_words:])
            lines.append(self.truncate(rem, font_key, size, max_width))
        else:
            lines.append(self.truncate(current, font_key, size, max_width))
        return lines

    def truncate(self, text: str, font_key: str, size: float, max_width: float) -> str:
        if self.measure(text, font_key, size) <= max_width:
            return text
        ell = "..."
        ell_w = self.measure(ell, font_key, size)
        out = ""
        for ch in text:
            if self.measure(out + ch, font_key, size) + ell_w > max_width:
                break
            out += ch
        return out.rstrip() + ell

    def subset_woff_b64(self, font_key: str, chars: Set[str]) -> str:
        clean_chars = "".join(sorted(set(chars) | {" "}))
        cache_key = (font_key, clean_chars)
        if cache_key in self._subset_cache:
            return self._subset_cache[cache_key]

        opts = ft_subset.Options()
        opts.flavor = "woff"
        opts.layout_features = ["*"]
        opts.desubroutinize = False
        opts.name_IDs = [1, 2, 4, 6]
        opts.drop_tables += ["DSIG", "GPOS"] if font_key == "mono" else ["DSIG"]

        font = ft_subset.load_font(str(self._paths[font_key]), opts)
        subsetter = ft_subset.Subsetter(options=opts)
        subsetter.populate(text=clean_chars)
        subsetter.subset(font)

        buf = io.BytesIO()
        font.save(buf)
        font.close()
        b64 = base64.b64encode(buf.getvalue()).decode("ascii")
        self._subset_cache[cache_key] = b64
        return b64

    def font_face_css(self, used_chars: Dict[str, Set[str]]) -> str:
        rules: List[str] = []
        for key in ("b500", "b700", "b800", "mono"):
            chars = used_chars.get(key)
            if not chars:
                continue
            spec = FONT_SPECS[key]
            b64 = self.subset_woff_b64(key, chars)
            rules.append(
                f"@font-face{{font-family:'{spec['family']}';font-weight:{spec['weight']};"
                f"font-style:normal;src:url('data:font/woff;base64,{b64}') format('woff');}}"
            )
        return "\n".join(rules)


# ---------------------------------------------------------------------------
# SVG Card Builder: Automatic character tracking, XML validation, reduced motion
# ---------------------------------------------------------------------------

class SvgCard:
    """Builds a GitHub-sandbox-compatible SVG with subsetted WOFF fonts and reduced-motion CSS."""

    def __init__(
        self,
        width: int,
        height: int,
        fonts: FontEngine,
        *,
        static: bool = False,
        draw_frame: bool = True,
        frame_bg: str = BG_CARD,
        frame_border: str = BORDER_CARD,
        radius: int = CARD_RADIUS,
        title: str = "",
    ) -> None:
        self.width = width
        self.height = height
        self.fonts = fonts
        self.static = static
        self.draw_frame = draw_frame
        self.frame_bg = frame_bg
        self.frame_border = frame_border
        self.radius = radius
        self.title = title

        self.defs: List[str] = []
        self.styles: List[str] = []
        self.reduced_styles: List[str] = []
        self.body: List[str] = []
        self.used_chars: Dict[str, Set[str]] = {k: set() for k in FONT_SPECS}

    def track(self, font_key: str, text: str) -> None:
        self.used_chars[font_key].update(str(text))

    def add_def(self, snippet: str) -> None:
        self.defs.append(snippet)

    def add_style(self, css: str) -> None:
        self.styles.append(css)

    def add_reduced_style(self, css: str) -> None:
        self.reduced_styles.append(css)

    def add(self, snippet: str) -> None:
        self.body.append(snippet)

    def text_el(
        self,
        x: float,
        y: float,
        content: str,
        font_key: str,
        size: float,
        fill: str = TEXT_PRIMARY,
        *,
        anchor: str = "start",
        letter_spacing: float = 0.0,
        cls: str = "",
        extra: str = "",
        opacity: Optional[float] = None,
    ) -> str:
        self.track(font_key, content)
        spec = FONT_SPECS[font_key]
        attrs = [
            f'x="{fnum(x)}"',
            f'y="{fnum(y)}"',
            f'font-family="\'{spec["family"]}\',{spec["fallback"]}"',
            f'font-weight="{spec["weight"]}"',
            f'font-size="{fnum(size)}"',
            f'fill="{fill}"',
        ]
        if anchor != "start":
            attrs.append(f'text-anchor="{anchor}"')
        if letter_spacing:
            attrs.append(f'letter-spacing="{fnum(letter_spacing)}"')
        if opacity is not None:
            attrs.append(f'opacity="{fnum(opacity)}"')
        if cls:
            attrs.append(f'class="{esc(cls)}"')
        if extra:
            attrs.append(extra)
        return f'<text {" ".join(attrs)}>{esc(content)}</text>'

    def add_text(self, *args: Any, **kwargs: Any) -> None:
        self.body.append(self.text_el(*args, **kwargs))

    def icon_group(
        self,
        icons: Dict[str, Dict[str, str]],
        slug: str,
        x: float,
        y: float,
        size: float,
        fill: Optional[str] = None,
        opacity: float = 1.0,
        extra: str = "",
    ) -> str:
        item = icons.get(slug) or icons.get("globe")
        path_d = item["path"]
        color = fill if fill is not None else ("#" + item["hex"])
        scale = size / 24.0
        op = f' opacity="{fnum(opacity)}"' if opacity < 0.999 else ""
        ex = f" {extra}" if extra else ""
        return (
            f'<g transform="translate({fnum(x)},{fnum(y)}) scale({fnum(scale, 4)})"{op}{ex}>'
            f'<path d="{esc(path_d)}" fill="{esc(color)}"/></g>'
        )

    def render(self) -> str:
        font_css = self.fonts.font_face_css(self.used_chars)
        base_css = (
            "svg{shape-rendering:geometricPrecision;text-rendering:geometricPrecision;}\n"
            "text{user-select:none;}"
        )
        anim_css = "\n".join(self.styles) if not self.static else ""
        rm_inner = "*,*::before,*::after{animation:none !important;transition:none !important;}\n" + "\n".join(
            self.reduced_styles
        )
        rm_css = f"@media (prefers-reduced-motion: reduce){{\n{rm_inner}\n}}"

        style_parts = [font_css, base_css]
        if anim_css:
            style_parts.append(anim_css)
        if not self.static:
            style_parts.append(rm_css)
        elif self.reduced_styles:
            style_parts.append("\n".join(self.reduced_styles))

        style_block = "\n".join(p for p in style_parts if p.strip())

        frame_svg = ""
        if self.draw_frame:
            frame_svg = (
                f'<rect x="0.5" y="0.5" width="{self.width - 1}" height="{self.height - 1}" '
                f'rx="{self.radius}" ry="{self.radius}" fill="{self.frame_bg}" '
                f'stroke="{self.frame_border}" stroke-width="1"/>'
            )

        title_svg = f"<title>{esc(self.title)}</title>" if self.title else ""
        defs_inner = "\n".join(self.defs)
        defs_svg = f"<defs>\n{defs_inner}\n</defs>" if defs_inner else ""
        body_svg = "\n".join(self.body)

        svg = (
            f'<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" '
            f'width="{self.width}" height="{self.height}" viewBox="0 0 {self.width} {self.height}" '
            f'role="img" aria-label="{esc(self.title or "GitHub Profile Card")}">\n'
            f"{title_svg}\n"
            f"<style><![CDATA[\n{style_block}\n]]></style>\n"
            f"{defs_svg}\n"
            f"{frame_svg}\n"
            f"{body_svg}\n"
            f"</svg>\n"
        )

        # Strict XML validation guarantees every & is escaped and markup is well-formed.
        try:
            ET.fromstring(svg.encode("utf-8"))
        except ET.ParseError as exc:
            raise ValueError(f"Invalid SVG generated for {self.title or 'card'}: {exc}") from exc
        return svg


# ---------------------------------------------------------------------------
# Data Layer: GitHub GraphQL -> Public REST/Contributions Fallback -> Sample
# ---------------------------------------------------------------------------

@dataclass
class ContributionDay:
    date: str
    count: int
    level: int  # 0..5


@dataclass
class AchievementItem:
    slug: str
    name: str
    tier: str       # default, bronze, silver, gold
    multiplier: str # "", "x2", "x3", "x4"
    subtitle: str


@dataclass
class ProfileData:
    username: str
    name: str
    created_at: str
    account_years: float
    followers: int
    repos: int
    stars: int
    contributed_to: int
    commits: Optional[int]  # Exact commit count from GraphQL when available
    prs: int
    issues: int
    total_contributions: int
    calendar: List[ContributionDay]
    languages: List[Tuple[str, int]]  # sorted (lang, bytes)
    achievements: List[AchievementItem]
    avatar_b64: str
    avatar_mime: str
    avatar_tiles: List[Tuple[int, int, str]]  # (gx, gy, #RRGGBB)
    current_streak: int
    current_streak_range: Tuple[str, str]
    longest_streak: int
    longest_streak_range: Tuple[str, str]
    weekly_totals: List[int]  # 52 weeks
    is_sample: bool = False
    data_source: str = "github"


ACHIEVEMENT_META: Dict[str, Tuple[str, str]] = {
    "pull-shark": ("Pull Shark", "Merged pull requests"),
    "yolo": ("YOLO", "Merged PR without review"),
    "quickdraw": ("Quickdraw", "Closed issue or PR fast"),
    "starstruck": ("Starstruck", "Repository earned stars"),
    "pair-extraordinaire": ("Pair Extraordinaire", "Co-authored merged PR"),
    "galaxy-brain": ("Galaxy Brain", "Accepted discussion answer"),
    "arctic-code-vault-contributor": ("Arctic Vault", "2020 Code Vault archive"),
    "public-sponsor": ("Public Sponsor", "Sponsored open source"),
    "heart-on-your-sleeve": ("Heart on Sleeve", "Reacted with heart"),
    "open-sourcerer": ("Open Sourcerer", "Public PRs merged"),
}


def http_request(
    url: str,
    *,
    headers: Optional[Dict[str, str]] = None,
    data: Optional[bytes] = None,
    timeout: int = 18,
) -> bytes:
    hdrs = {"User-Agent": "Siva1014-Profile-Renderer/1.0"}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, data=data, headers=hdrs)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def http_json(
    url: str,
    *,
    headers: Optional[Dict[str, str]] = None,
    payload: Optional[Dict[str, Any]] = None,
    timeout: int = 18,
) -> Any:
    hdrs = dict(headers or {})
    body = None
    if payload is not None:
        hdrs["Content-Type"] = "application/json"
        body = json.dumps(payload).encode("utf-8")
    raw = http_request(url, headers=hdrs, data=body, timeout=timeout)
    return json.loads(raw.decode("utf-8"))


def map_heat_level(count: int, max_count: int, raw_level: Optional[int] = None) -> int:
    """Map contribution count onto our 6-step heat scale (0..5)."""
    if count <= 0:
        return 0
    if max_count <= 4:
        return min(5, count + 1)
    ratio = count / max(1, max_count)
    if ratio >= 0.72:
        return 5
    if ratio >= 0.48:
        return 4
    if ratio >= 0.28:
        return 3
    if ratio >= 0.12:
        return 2
    return 1


def compute_streaks(days: List[ContributionDay]) -> Tuple[int, Tuple[str, str], int, Tuple[str, str]]:
    if not days:
        return 0, ("", ""), 0, ("", "")
    ordered = sorted(days, key=lambda d: d.date)

    # Longest streak
    best_len = 0
    best_start = best_end = ordered[0].date
    cur_len = 0
    cur_start = ordered[0].date
    for d in ordered:
        if d.count > 0:
            if cur_len == 0:
                cur_start = d.date
            cur_len += 1
            if cur_len >= best_len:
                best_len = cur_len
                best_start = cur_start
                best_end = d.date
        else:
            cur_len = 0

    # Current streak: if today has 0, allow continuing from yesterday (standard GitHub streak logic)
    idx = len(ordered) - 1
    if ordered[idx].count == 0 and idx > 0 and ordered[idx - 1].count > 0:
        idx -= 1

    now_len = 0
    now_end = ordered[idx].date
    now_start = ordered[idx].date
    while idx >= 0 and ordered[idx].count > 0:
        now_len += 1
        now_start = ordered[idx].date
        idx -= 1

    if now_len == 0:
        now_start = now_end = ordered[-1].date

    return now_len, (now_start, now_end), best_len, (best_start, best_end)


def compute_weekly_totals(days: List[ContributionDay]) -> List[int]:
    if not days:
        return [0] * 52
    ordered = sorted(days, key=lambda d: d.date)
    # Chunk from the end into 52 7-day buckets
    weeks: List[int] = []
    n = len(ordered)
    for w in range(52):
        end = n - (51 - w) * 7
        start = max(0, end - 7)
        if end <= 0:
            weeks.append(0)
        else:
            weeks.append(sum(d.count for d in ordered[start:end]))
    return weeks


def scrape_contributions_calendar(username: str) -> Tuple[List[ContributionDay], int]:
    """Scrape exact daily counts from github.com/users/<username>/contributions."""
    raw = http_request(
        f"https://github.com/users/{urllib.parse.quote(username)}/contributions",
        headers={"Accept": "text/html"},
    ).decode("utf-8", errors="ignore")

    # Map component ID -> exact count parsed from <tool-tip for="...">
    tip_counts: Dict[str, int] = {}
    for m in re.finditer(
        r'<tool-tip[^>]*for="(contribution-day-component-[^"]+)"[^>]*>([^<]+)</tool-tip>',
        raw,
    ):
        cid, text = m.group(1), m.group(2).strip()
        num_m = re.match(r"(\d[\d,]*)\s+contribution", text)
        tip_counts[cid] = int(num_m.group(1).replace(",", "")) if num_m else 0

    cells: List[Tuple[str, int, int]] = []
    for m in re.finditer(r"<td\b[^>]*>", raw):
        tag = m.group(0)
        dm = re.search(r'data-date="(\d{4}-\d{2}-\d{2})"', tag)
        if not dm:
            continue
        date_s = dm.group(1)
        im = re.search(r'id="(contribution-day-component-[^"]+)"', tag)
        lm = re.search(r'data-level="(\d)"', tag)
        raw_lvl = int(lm.group(1)) if lm else 0
        cid = im.group(1) if im else ""
        cnt = tip_counts.get(cid, raw_lvl)
        cells.append((date_s, cnt, raw_lvl))

    cells.sort(key=lambda x: x[0])
    max_c = max((c for _, c, _ in cells), default=1)
    days = [
        ContributionDay(date=d, count=c, level=map_heat_level(c, max_c, lvl))
        for d, c, lvl in cells
    ]
    total_m = re.search(r"(\d[\d,]*)\s+contributions?\s+in\s+the\s+last\s+year", raw)
    total = int(total_m.group(1).replace(",", "")) if total_m else sum(d.count for d in days)
    return days, total


def scrape_achievements(username: str) -> List[AchievementItem]:
    """Scrape earned achievements and tiers from github.com/<username>?tab=achievements."""
    try:
        raw = http_request(
            f"https://github.com/{urllib.parse.quote(username)}?tab=achievements",
            headers={"Accept": "text/html"},
        ).decode("utf-8", errors="ignore")
    except Exception:
        return []

    seen: Set[str] = set()
    items: List[AchievementItem] = []
    for m in re.finditer(r'achievement=([a-z0-9-]+)([\s\S]{0,700}?)</a>', raw):
        slug = m.group(1)
        if slug in seen:
            continue
        seen.add(slug)
        chunk = m.group(2)

        tier = "default"
        if "-gold-" in chunk or "tier-label--gold" in chunk:
            tier = "gold"
        elif "-silver-" in chunk or "tier-label--silver" in chunk:
            tier = "silver"
        elif "-bronze-" in chunk or "tier-label--bronze" in chunk:
            tier = "bronze"

        mult_m = re.search(r"achievement-tier-label[^>]*>\s*(x\d+)\s*<", chunk)
        multiplier = mult_m.group(1) if mult_m else ""

        name, subtitle = ACHIEVEMENT_META.get(
            slug, (slug.replace("-", " ").title(), "GitHub Achievement")
        )
        items.append(
            AchievementItem(
                slug=slug,
                name=name,
                tier=tier,
                multiplier=multiplier,
                subtitle=subtitle,
            )
        )
    return items


def build_avatar_assets(avatar_url: str, fallback_initials: str = "S") -> Tuple[str, str, List[Tuple[int, int, str]]]:
    """Download avatar, return embedded JPEG base64 + ~450 sampled mosaic tiles inside a circle."""
    img: Optional[Image.Image] = None
    if avatar_url and not OFFLINE_SAMPLE:
        try:
            raw = http_request(avatar_url, timeout=15)
            img = Image.open(io.BytesIO(raw)).convert("RGB")
        except Exception:
            img = None

    if img is None:
        # Clean synthetic warm monogram fallback if completely offline
        img = Image.new("RGB", (240, 240), hex_to_rgb("#191C22"))
        dr = ImageDraw.Draw(img)
        for y in range(240):
            c = lerp_hex("#FF8A3D", "#FFD45C", y / 239.0)
            dr.line([(0, y), (240, y)], fill=hex_to_rgb(c))
        dr.ellipse([36, 36, 204, 204], fill=hex_to_rgb("#0F1012"))

    # Crop square center and resize for compact SVG embedding
    w, h = img.size
    side = min(w, h)
    left = (w - side) // 2
    top = (h - side) // 2
    sq = img.crop((left, top, left + side, top + side))

    photo = sq.resize((220, 220), Image.Resampling.LANCZOS)
    buf = io.BytesIO()
    photo.save(buf, format="JPEG", quality=85, optimize=True)
    b64 = base64.b64encode(buf.getvalue()).decode("ascii")

    # Sample 24x24 grid masked to circle -> ~452 tiles
    grid_n = 24
    small = sq.resize((grid_n, grid_n), Image.Resampling.BILINEAR)
    px = small.load()
    tiles: List[Tuple[int, int, str]] = []
    half = (grid_n - 1) / 2.0
    radius_sq = (grid_n / 2.0 + 0.12) ** 2
    for gy in range(grid_n):
        for gx in range(grid_n):
            dx = gx - half
            dy = gy - half
            if dx * dx + dy * dy <= radius_sq:
                r, g, b = px[gx, gy]
                tiles.append((gx, gy, rgb_to_hex(r, g, b)))

    return b64, "image/jpeg", tiles


def fetch_via_graphql(username: str, token: str) -> Dict[str, Any]:
    query = """
    query($login: String!) {
      user(login: $login) {
        name
        createdAt
        avatarUrl(size: 320)
        followers { totalCount }
        repositories(first: 100, ownerAffiliations: OWNER, isFork: false, orderBy: {field: UPDATED_AT, direction: DESC}) {
          totalCount
          nodes {
            stargazerCount
            languages(first: 10, orderBy: {field: SIZE, direction: DESC}) {
              edges {
                size
                node { name }
              }
            }
          }
        }
        repositoriesContributedTo(first: 1, contributionTypes: [COMMIT, ISSUE, PULL_REQUEST, REPOSITORY]) {
          totalCount
        }
        contributionsCollection {
          totalCommitContributions
          totalPullRequestContributions
          totalIssueContributions
          restrictedContributionsCount
          contributionCalendar {
            totalContributions
            weeks {
              contributionDays {
                date
                contributionCount
                contributionLevel
              }
            }
          }
        }
      }
    }
    """
    resp = http_json(
        "https://api.github.com/graphql",
        headers={"Authorization": f"Bearer {token}"},
        payload={"query": query, "variables": {"login": username}},
    )
    if "errors" in resp and not resp.get("data", {}).get("user"):
        raise RuntimeError(f"GraphQL error: {resp['errors']}")
    user = resp["data"]["user"]
    if not user:
        raise RuntimeError(f"GitHub user {username} not found via GraphQL")

    repos_conn = user["repositories"]
    stars = sum(int(n["stargazerCount"]) for n in repos_conn["nodes"])
    lang_bytes: Dict[str, int] = {}
    for node in repos_conn["nodes"]:
        for edge in node["languages"]["edges"]:
            lname = edge["node"]["name"]
            lang_bytes[lname] = lang_bytes.get(lname, 0) + int(edge["size"])

    cc = user["contributionsCollection"]
    raw_days: List[Tuple[str, int]] = []
    for week in cc["contributionCalendar"]["weeks"]:
        for d in week["contributionDays"]:
            raw_days.append((d["date"], int(d["contributionCount"])))
    raw_days.sort(key=lambda x: x[0])
    max_c = max((c for _, c in raw_days), default=1)
    calendar = [
        ContributionDay(date=d, count=c, level=map_heat_level(c, max_c))
        for d, c in raw_days
    ]

    commits = int(cc["totalCommitContributions"]) + int(cc.get("restrictedContributionsCount", 0))
    return {
        "name": user.get("name") or username,
        "created_at": user["createdAt"],
        "avatar_url": user["avatarUrl"],
        "followers": int(user["followers"]["totalCount"]),
        "repos": int(repos_conn["totalCount"]),
        "stars": stars,
        "contributed_to": int(user["repositoriesContributedTo"]["totalCount"]),
        "commits": commits,
        "prs": int(cc["totalPullRequestContributions"]),
        "issues": int(cc["totalIssueContributions"]),
        "total_contributions": int(cc["contributionCalendar"]["totalContributions"]),
        "calendar": calendar,
        "languages": sorted(lang_bytes.items(), key=lambda kv: kv[1], reverse=True),
        "data_source": "graphql",
    }


def fetch_via_public_rest(username: str) -> Dict[str, Any]:
    """Fetch 100% real public GitHub stats + contributions calendar when GITHUB_TOKEN is not set."""
    user = http_json(f"https://api.github.com/users/{urllib.parse.quote(username)}")
    repos_list = http_json(
        f"https://api.github.com/users/{urllib.parse.quote(username)}/repos?per_page=100&type=owner"
    )
    own_repos = [r for r in repos_list if not r.get("fork")]
    stars = sum(int(r.get("stargazers_count", 0)) for r in own_repos)

    lang_bytes: Dict[str, int] = {}
    for r in own_repos[:25]:
        lurl = r.get("languages_url")
        if not lurl:
            continue
        try:
            ldata = http_json(lurl)
            for k, v in ldata.items():
                lang_bytes[k] = lang_bytes.get(k, 0) + int(v)
        except Exception:
            pass

    prs = 0
    issues = 0
    try:
        pr_res = http_json(
            f"https://api.github.com/search/issues?q=author:{urllib.parse.quote(username)}+type:pr&per_page=1"
        )
        prs = int(pr_res.get("total_count", 0))
    except Exception:
        pass
    try:
        iss_res = http_json(
            f"https://api.github.com/search/issues?q=author:{urllib.parse.quote(username)}+type:issue&per_page=1"
        )
        issues = int(iss_res.get("total_count", 0))
    except Exception:
        pass

    calendar, total_contribs = scrape_contributions_calendar(username)
    return {
        "name": user.get("name") or username,
        "created_at": user.get("created_at") or "2025-08-12T00:00:00Z",
        "avatar_url": user.get("avatar_url") or f"https://avatars.githubusercontent.com/{username}?s=320",
        "followers": int(user.get("followers", 0)),
        "repos": int(user.get("public_repos", len(own_repos))),
        "stars": stars,
        "contributed_to": len(own_repos),
        "commits": None,  # Exact commit breakdown requires GraphQL token; show real Contribs truthfully
        "prs": prs,
        "issues": issues,
        "total_contributions": total_contribs,
        "calendar": calendar,
        "languages": sorted(lang_bytes.items(), key=lambda kv: kv[1], reverse=True),
        "data_source": "public-rest",
    }


def build_sample_data(username: str, display_name: str) -> ProfileData:
    """Clearly labelled offline sample fallback (never used when GitHub is reachable)."""
    today = dt.date.today()
    days: List[ContributionDay] = []
    for i in range(370, -1, -1):
        d = today - dt.timedelta(days=i)
        # Deterministic realistic pattern
        v = ((i * 7 + d.weekday() * 3) % 9) if (i % 3 != 0) else 0
        if d.weekday() in (5, 6) and v > 2:
            v //= 2
        days.append(ContributionDay(date=d.isoformat(), count=v, level=map_heat_level(v, 8)))

    avatar_b64, avatar_mime, tiles = build_avatar_assets("")
    cur_s, cur_r, long_s, long_r = compute_streaks(days)
    return ProfileData(
        username=username,
        name=display_name,
        created_at="2025-08-12T05:37:08Z",
        account_years=1.0,
        followers=1,
        repos=3,
        stars=0,
        contributed_to=3,
        commits=120,
        prs=12,
        issues=0,
        total_contributions=sum(d.count for d in days),
        calendar=days,
        languages=[("JavaScript", 118605), ("CSS", 112481), ("HTML", 57157)],
        achievements=[
            AchievementItem("pull-shark", "Pull Shark", "silver", "x2", "Merged pull requests"),
            AchievementItem("yolo", "YOLO", "default", "", "Merged PR without review"),
        ],
        avatar_b64=avatar_b64,
        avatar_mime=avatar_mime,
        avatar_tiles=tiles,
        current_streak=cur_s,
        current_streak_range=cur_r,
        longest_streak=long_s,
        longest_streak_range=long_r,
        weekly_totals=compute_weekly_totals(days),
        is_sample=True,
        data_source="sample",
    )


def load_profile_data(cfg: Dict[str, Any]) -> ProfileData:
    username = cfg["username"]
    if OFFLINE_SAMPLE:
        return build_sample_data(username, cfg["name"])

    raw: Optional[Dict[str, Any]] = None
    if GITHUB_TOKEN:
        try:
            raw = fetch_via_graphql(username, GITHUB_TOKEN)
            print(f"[data] Loaded live GraphQL data for {username}")
        except Exception as exc:
            print(f"[warn] GraphQL fetch failed ({exc}); falling back to public GitHub API", file=sys.stderr)

    if raw is None:
        try:
            raw = fetch_via_public_rest(username)
            print(f"[data] Loaded live public GitHub REST + contributions data for {username}")
        except Exception as exc:
            print(f"[warn] Public GitHub fetch failed ({exc}); using clearly labelled sample data", file=sys.stderr)
            return build_sample_data(username, cfg["name"])

    achievements = scrape_achievements(username)
    avatar_b64, avatar_mime, tiles = build_avatar_assets(raw["avatar_url"])

    created = parse_iso_date(raw["created_at"])
    today = dt.date.today()
    age_years = max(0.1, (today - created).days / 365.25)

    cal = raw["calendar"]
    cur_s, cur_r, long_s, long_r = compute_streaks(cal)
    weekly = compute_weekly_totals(cal)

    return ProfileData(
        username=username,
        name=cfg["name"],
        created_at=raw["created_at"],
        account_years=age_years,
        followers=raw["followers"],
        repos=raw["repos"],
        stars=raw["stars"],
        contributed_to=raw["contributed_to"],
        commits=raw["commits"],
        prs=raw["prs"],
        issues=raw["issues"],
        total_contributions=raw["total_contributions"],
        calendar=cal,
        languages=raw["languages"],
        achievements=achievements,
        avatar_b64=avatar_b64,
        avatar_mime=avatar_mime,
        avatar_tiles=tiles,
        current_streak=cur_s,
        current_streak_range=cur_r,
        longest_streak=long_s,
        longest_streak_range=long_r,
        weekly_totals=weekly,
        is_sample=False,
        data_source=raw["data_source"],
    )


def add_sample_badge(card: SvgCard, right_x: float, y: float) -> None:
    """Stamp a clear SAMPLE DATA pill only if offline fallback data is active."""
    label = "SAMPLE DATA"
    w = card.fonts.measure(label, "mono", 10.5, letter_spacing=0.6) + 18
    x = right_x - w
    card.add(
        f'<rect x="{fnum(x)}" y="{fnum(y - 14)}" width="{fnum(w)}" height="20" rx="10" '
        f'fill="#2A1D12" stroke="{ACCENT_TANGERINE}" stroke-width="1"/>'
    )
    card.add_text(x + w / 2, y, label, "mono", 10.5, ACCENT_TANGERINE, anchor="middle", letter_spacing=0.6)


# ---------------------------------------------------------------------------
# Card 1: Header (Avatar mosaic + 52 weekly radial bars + 8 orbiting logos + typewriter)
# ---------------------------------------------------------------------------

def render_header(cfg: Dict[str, Any], data: ProfileData, fonts: FontEngine, icons: Dict[str, Any]) -> str:
    w, h = W_FULL, 424
    card = SvgCard(w, h, fonts, static=STATIC_MODE, title=f"{cfg['name']} — GitHub Profile Header")

    cx, cy = 214.0, 194.0
    r_avatar = 80.0
    r_ring = 89.0
    r_bars_in = 104.0
    r_orbit = 152.0

    # Subtle ambient warm radial glow behind avatar (charcoal-warm, never purple/cyan)
    card.add_def(
        f'<radialGradient id="hdr-glow" cx="50%" cy="50%" r="50%">'
        f'<stop offset="0%" stop-color="{ACCENT_TANGERINE}" stop-opacity="0.16"/>'
        f'<stop offset="55%" stop-color="{ACCENT_BUTTER}" stop-opacity="0.06"/>'
        f'<stop offset="100%" stop-color="{BG_CARD}" stop-opacity="0"/>'
        f'</radialGradient>'
    )
    card.add_def(
        f'<linearGradient id="hdr-ring-grad" x1="0%" y1="0%" x2="100%" y2="100%">'
        f'<stop offset="0%" stop-color="{ACCENT_TANGERINE}"/>'
        f'<stop offset="48%" stop-color="{ACCENT_BUTTER}"/>'
        f'<stop offset="85%" stop-color="{ACCENT_SAGE}"/>'
        f'<stop offset="100%" stop-color="{ACCENT_TANGERINE}"/>'
        f'</linearGradient>'
    )
    card.add_def(
        f'<linearGradient id="hdr-scan-grad" x1="0%" y1="0%" x2="100%" y2="0%">'
        f'<stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>'
        f'<stop offset="45%" stop-color="#FFF5DC" stop-opacity="0.55"/>'
        f'<stop offset="55%" stop-color="#FFFFFF" stop-opacity="0.82"/>'
        f'<stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>'
        f'</linearGradient>'
    )
    card.add_def(
        f'<clipPath id="hdr-avatar-clip"><circle cx="{fnum(cx)}" cy="{fnum(cy)}" r="{fnum(r_avatar)}"/></clipPath>'
    )

    # Background warm radial aura + subtle dot texture on right
    card.add(f'<circle cx="{fnum(cx)}" cy="{fnum(cy)}" r="196" fill="url(#hdr-glow)"/>')
    card.add(f'<line x1="408" y1="34" x2="408" y2="{h - 34}" stroke="{BORDER_CARD}" stroke-width="1" stroke-dasharray="3 5" opacity="0.85"/>')

    # --- 52 radial weekly contribution bars halo ---
    weekly = data.weekly_totals[-52:] if len(data.weekly_totals) >= 52 else ([0] * (52 - len(data.weekly_totals)) + data.weekly_totals)
    max_w = max(weekly) if any(weekly) else 1
    bars_svg = ['<g id="weekly-halo">']
    for i, wval in enumerate(weekly):
        angle = -math.pi / 2.0 + (2.0 * math.pi * i) / 52.0
        lvl = map_heat_level(wval, max_w)
        col = HEAT_SCALE[lvl]
        bar_len = 6.0 + (26.0 * (wval / max_w) ** 0.72) if wval > 0 else 5.0
        x1 = cx + math.cos(angle) * r_bars_in
        y1 = cy + math.sin(angle) * r_bars_in
        x2 = cx + math.cos(angle) * (r_bars_in + bar_len)
        y2 = cy + math.sin(angle) * (r_bars_in + bar_len)
        delay = (i * 0.04) % 2.4
        cls = "rad-bar" if not STATIC_MODE else ""
        bars_svg.append(
            f'<line x1="{fnum(x1)}" y1="{fnum(y1)}" x2="{fnum(x2)}" y2="{fnum(y2)}" '
            f'stroke="{col}" stroke-width="3.2" stroke-linecap="round" '
            f'class="{cls}" style="animation-delay:{fnum(delay)}s"/>'
        )
    bars_svg.append("</g>")
    card.add("\n".join(bars_svg))

    # --- Dashed circular orbit track + 8 orbiting tech logos ---
    card.add(
        f'<circle cx="{fnum(cx)}" cy="{fnum(cy)}" r="{fnum(r_orbit)}" fill="none" '
        f'stroke="{BORDER_SUBTLE}" stroke-width="1.2" stroke-dasharray="4 6"/>'
    )
    orbit_slugs = cfg.get("header_orbit_icons", ["flutter", "dart", "riverpod", "firebase", "react", "javascript", "vite", "nodedotjs"])[:8]
    orbit_parts = [f'<g class="orbit-ring" transform-origin="{fnum(cx)} {fnum(cy)}">']
    for idx, slug in enumerate(orbit_slugs):
        ang = (2.0 * math.pi * idx) / len(orbit_slugs) - math.pi / 2.0
        ox = cx + math.cos(ang) * r_orbit
        oy = cy + math.sin(ang) * r_orbit
        ic = icons.get(slug) or icons["globe"]
        ic_col = "#" + ic["hex"]
        # Harmonize dark/purple/cyan brand defaults for crisp readability on charcoal orbit badges
        orbit_overrides = {
            "vite": ACCENT_BUTTER,
            "react": "#5FAAD0",
            "flutter": "#5CB4EC",
            "dart": "#4CA8E0",
            "riverpod": "#59B3DA",
        }
        if slug in orbit_overrides:
            ic_col = orbit_overrides[slug]
        elif rel_luminance(ic_col) < 0.16:
            ic_col = TEXT_PRIMARY
        orbit_parts.append(
            f'<g class="orbit-node" transform="translate({fnum(ox)},{fnum(oy)})">'
            f'<g class="orbit-upright">'
            f'<circle cx="0" cy="0" r="15.5" fill="#16181D" stroke="{BORDER_SUBTLE}" stroke-width="1.2"/>'
            f'{card.icon_group(icons, slug, -8.5, -8.5, 17, fill=ic_col)}'
            f'</g></g>'
        )
    orbit_parts.append("</g>")
    card.add("\n".join(orbit_parts))

    # --- Spinning tangerine-butter-sage gradient ring ---
    card.add(
        f'<circle cx="{fnum(cx)}" cy="{fnum(cy)}" r="{fnum(r_ring)}" fill="none" '
        f'stroke="url(#hdr-ring-grad)" stroke-width="4.2" stroke-dasharray="470 50" '
        f'stroke-linecap="round" class="spin-ring"/>'
    )
    card.add(f'<circle cx="{fnum(cx)}" cy="{fnum(cy)}" r="{fnum(r_avatar + 2.5)}" fill="#14161A" stroke="{BORDER_CARD}" stroke-width="1"/>')

    # --- Avatar: ~450 sampled color tiles assembling -> cross-fade to real photo -> scan sweep -> scatter (14s loop) ---
    grid_n = 24
    tile_pitch = (2.0 * r_avatar) / grid_n
    x_start = cx - r_avatar
    y_start = cy - r_avatar

    card.add('<g clip-path="url(#hdr-avatar-clip)">')
    card.add(f'<circle cx="{fnum(cx)}" cy="{fnum(cy)}" r="{fnum(r_avatar)}" fill="#14161A"/>')

    if not STATIC_MODE:
        tile_elems = ['<g class="mosaic-layer">']
        for idx, (gx, gy, col) in enumerate(data.avatar_tiles):
            tx = x_start + gx * tile_pitch
            ty = y_start + gy * tile_pitch
            # Deterministic radial scatter vector + rotation
            vx = (gx - (grid_n - 1) / 2.0)
            vy = (gy - (grid_n - 1) / 2.0)
            ang = math.atan2(vy, vx) + (((idx * 37) % 100) / 100.0 - 0.5) * 0.9
            dist = 52.0 + ((idx * 53) % 78)
            dx = math.cos(ang) * dist
            dy = math.sin(ang) * dist
            rot = (((idx * 71) % 320) - 160)
            delay = ((gx + gy) * 0.018 + ((idx * 17) % 19) * 0.014)
            tile_elems.append(
                f'<rect class="av-tile" x="{fnum(tx, 1)}" y="{fnum(ty, 1)}" '
                f'width="{fnum(tile_pitch + 0.55, 2)}" height="{fnum(tile_pitch + 0.55, 2)}" '
                f'rx="1" fill="{col}" '
                f'style="--dx:{fnum(dx, 1)}px;--dy:{fnum(dy, 1)}px;--r:{rot}deg;animation-delay:{fnum(delay, 2)}s"/>'
            )
        tile_elems.append("</g>")
        card.add("\n".join(tile_elems))

    # Real circular photo (cross-fades in cleanly over assembled tiles)
    card.add(
        f'<image class="av-photo" href="data:{data.avatar_mime};base64,{data.avatar_b64}" '
        f'x="{fnum(cx - r_avatar)}" y="{fnum(cy - r_avatar)}" '
        f'width="{fnum(r_avatar * 2)}" height="{fnum(r_avatar * 2)}" preserveAspectRatio="xMidYMid slice"/>'
    )

    # Diagonal light scan sweep across the photo
    if not STATIC_MODE:
        card.add(
            f'<g class="scan-sweep">'
            f'<rect x="{fnum(cx - r_avatar - 70)}" y="{fnum(cy - r_avatar - 30)}" '
            f'width="48" height="{fnum(r_avatar * 2 + 60)}" fill="url(#hdr-scan-grad)" '
            f'transform="rotate(20 {fnum(cx)} {fnum(cy)})"/>'
            f'</g>'
        )
    card.add("</g>")  # end avatar clip

    # --- Small status bubble centered cleanly below the orbit halo ---
    status_txt = cfg.get("status_bubble", "Building with Flutter")
    sb_tw = fonts.measure(status_txt, "mono", 11.5)
    sb_w = sb_tw + 34.0
    sb_x = cx - sb_w / 2.0
    sb_y = 378.0
    card.add(
        f'<rect x="{fnum(sb_x)}" y="{fnum(sb_y)}" width="{fnum(sb_w)}" height="26" rx="13" '
        f'fill="#16181D" stroke="{BORDER_SUBTLE}" stroke-width="1"/>'
    )
    card.add(
        f'<circle cx="{fnum(sb_x + 14)}" cy="{fnum(sb_y + 13)}" r="4.2" fill="{ACCENT_SAGE}" class="pulse-dot"/>'
    )
    card.add_text(sb_x + 24, sb_y + 17, status_txt, "mono", 11.5, TEXT_PRIMARY)

    # --- Right side content (x = 436..1236) ---
    rx = 436.0
    right_w = 800.0

    # Prompt line: ~/github $ whoami
    p1 = "~/github "
    p2 = "$ "
    p3 = "whoami"
    w_p1 = fonts.measure(p1, "mono", 15)
    w_p2 = fonts.measure(p2, "mono", 15)
    card.add_text(rx, 64, p1, "mono", 15, TEXT_MUTED)
    card.add_text(rx + w_p1, 64, p2, "mono", 15, ACCENT_TANGERINE)
    card.add_text(rx + w_p1 + w_p2, 64, p3, "mono", 15, TEXT_PRIMARY)

    if data.is_sample:
        add_sample_badge(card, rx + right_w, 60)

    # Name in Bricolage Grotesque 800 at 70px (exact requested spec!)
    name_txt = cfg["name"]
    name_size = 70.0
    name_w = fonts.measure(name_txt, "b800", name_size)
    if name_w > right_w:
        name_size = max(52.0, name_size * (right_w / name_w))
    card.add_text(rx, 138, name_txt, "b800", name_size, TEXT_PRIMARY, letter_spacing=-1.2)

    # Monospace typewriter cycling 4 roles with tangerine block cursor
    roles = cfg.get("header_roles", [cfg["role"]])[:4]
    role_y = 180.0
    role_fs = 19.5
    char_w = fonts.measure("M", "mono", role_fs)

    if STATIC_MODE:
        r0 = roles[0]
        r0_w = fonts.measure(r0, "mono", role_fs)
        card.add_text(rx, role_y, r0, "mono", role_fs, ACCENT_BUTTER)
        card.add(
            f'<rect x="{fnum(rx + r0_w + 4)}" y="{fnum(role_y - 17)}" width="11" height="21" rx="2" fill="{ACCENT_TANGERINE}"/>'
        )
    else:
        total_dur = 16.0  # 4s per role
        tw_css: List[str] = []
        for idx, role_str in enumerate(roles):
            n_ch = len(role_str)
            tw = fonts.measure(role_str, "mono", role_fs)
            # Clip rect starts at 0, expands to tw, holds, shrinks back to 0 during its 25% slot
            p_start = idx * 25.0
            p_typed = p_start + 8.5
            p_hold = p_start + 19.5
            p_erased = p_start + 24.2
            clip_id = f"tw-clip-{idx}"
            card.add_def(
                f'<clipPath id="{clip_id}">'
                f'<rect class="tw-mask-{idx}" x="{fnum(rx)}" y="{fnum(role_y - 24)}" width="0" height="32"/>'
                f'</clipPath>'
            )
            card.add(
                f'<g class="tw-role-{idx}" clip-path="url(#{clip_id})">'
                f'{card.text_el(rx, role_y, role_str, "mono", role_fs, ACCENT_BUTTER)}'
                f'</g>'
            )
            # Synchronized cursor for this role's active window
            card.add(
                f'<rect class="tw-cur-{idx}" x="{fnum(rx + 2)}" y="{fnum(role_y - 17)}" '
                f'width="10.5" height="21" rx="2" fill="{ACCENT_TANGERINE}"/>'
            )

            # Build smooth character-by-character keyframes (works in every browser including SVG img sandbox)
            mask_kf = [f"@keyframes twMask{idx}{{"]
            cur_kf = [f"@keyframes twCur{idx}{{"]
            if p_start > 0:
                mask_kf.append("0%{width:0px;}")
                cur_kf.append("0%{opacity:0;transform:translateX(0px);}")
            mask_kf.append(f"{fnum(p_start, 2)}%{{width:0px;}}")
            cur_kf.append(f"{fnum(max(0.0, p_start - 0.1), 2)}%{{opacity:0;transform:translateX(0px);}}")
            cur_kf.append(f"{fnum(p_start, 2)}%{{opacity:1;transform:translateX(0px);}}")

            # Typing steps
            for s in range(1, n_ch + 1):
                pct = p_start + (p_typed - p_start) * (s / n_ch)
                px_w = fonts.measure(role_str[:s], "mono", role_fs)
                mask_kf.append(f"{fnum(pct, 2)}%{{width:{fnum(px_w, 1)}px;}}")
                cur_kf.append(f"{fnum(pct, 2)}%{{opacity:1;transform:translateX({fnum(px_w + 2, 1)}px);}}")

            # Blink cursor during hold
            blink_steps = 5
            for b in range(1, blink_steps + 1):
                bp = p_typed + (p_hold - p_typed) * (b / blink_steps)
                op = "0.15" if b % 2 == 1 else "1"
                cur_kf.append(f"{fnum(bp, 2)}%{{opacity:{op};transform:translateX({fnum(tw + 2, 1)}px);}}")

            mask_kf.append(f"{fnum(p_hold, 2)}%{{width:{fnum(tw, 1)}px;}}")
            # Erase quickly
            for s in range(n_ch - 1, -1, -1):
                pct = p_hold + (p_erased - p_hold) * ((n_ch - s) / n_ch)
                px_w = fonts.measure(role_str[:s], "mono", role_fs)
                mask_kf.append(f"{fnum(pct, 2)}%{{width:{fnum(px_w, 1)}px;}}")
                cur_kf.append(f"{fnum(pct, 2)}%{{opacity:1;transform:translateX({fnum(px_w + 2, 1)}px);}}")

            mask_kf.append(f"{fnum(min(100.0, p_erased + 0.3), 2)}%{{width:0px;}}")
            cur_kf.append(f"{fnum(min(100.0, p_erased + 0.3), 2)}%{{opacity:0;transform:translateX(0px);}}")
            mask_kf.append("100%{width:0px;}}")
            cur_kf.append("100%{opacity:0;transform:translateX(0px);}}")

            tw_css.append("\n".join(mask_kf))
            tw_css.append("\n".join(cur_kf))
            tw_css.append(f".tw-mask-{idx}{{animation:twMask{idx} {fnum(total_dur)}s steps(1,end) infinite;}}")
            tw_css.append(f".tw-cur-{idx}{{animation:twCur{idx} {fnum(total_dur)}s steps(1,end) infinite;}}")

        card.add_style("\n".join(tw_css))
        # Reduced motion fallback: show role 0 full width, hide others
        r0_w = fonts.measure(roles[0], "mono", role_fs)
        rm_rules = [
            f".tw-mask-0{{width:{fnum(r0_w + 4, 1)}px !important;}}",
            f".tw-cur-0{{opacity:1 !important;transform:translateX({fnum(r0_w + 4, 1)}px) !important;}}",
        ]
        for idx in range(1, len(roles)):
            rm_rules.append(f".tw-mask-{idx}{{width:0px !important;}}")
            rm_rules.append(f".tw-cur-{idx}{{opacity:0 !important;}}")
        card.add_reduced_style("\n".join(rm_rules))

    # --- Info rows with small hand-drawn SVG icons ---
    info_y0 = 219.0
    row_gap = 29.0
    # 1. Location + Experience
    pin_icon = (
        f'<g transform="translate({fnum(rx)},{fnum(info_y0 - 13)})">'
        f'<path d="M8 1.5C4.96 1.5 2.5 3.96 2.5 7c0 4.05 5.5 8.5 5.5 8.5s5.5-4.45 5.5-8.5c0-3.04-2.46-5.5-5.5-5.5z" '
        f'fill="none" stroke="{ACCENT_TANGERINE}" stroke-width="1.5" stroke-linejoin="round"/>'
        f'<circle cx="8" cy="7" r="2" fill="{ACCENT_TANGERINE}"/></g>'
    )
    card.add(pin_icon)
    loc_line = f"{cfg['location']}  ·  {cfg['experience']}"
    card.add_text(rx + 26, info_y0, loc_line, "b500", 15, TEXT_PRIMARY)

    # 2. College
    y2 = info_y0 + row_gap
    cap_icon = (
        f'<g transform="translate({fnum(rx)},{fnum(y2 - 13)})">'
        f'<path d="M8 2.5L1 6l7 3.5L15 6 8 2.5z" fill="none" stroke="{ACCENT_SAGE}" stroke-width="1.5" stroke-linejoin="round"/>'
        f'<path d="M3.5 7.5v4c0 1.4 2 2.5 4.5 2.5s4.5-1.1 4.5-2.5v-4" fill="none" stroke="{ACCENT_SAGE}" stroke-width="1.5" stroke-linecap="round"/>'
        f'<line x1="14.5" y1="6.3" x2="14.5" y2="11.5" stroke="{ACCENT_SAGE}" stroke-width="1.4" stroke-linecap="round"/></g>'
    )
    card.add(cap_icon)
    col_line = f"{cfg['college']} ({cfg['college_years']})"
    card.add_text(rx + 26, y2, col_line, "b500", 15, TEXT_MUTED)

    # 3. Currently learning
    y3 = info_y0 + row_gap * 2
    learn_icon = (
        f'<g transform="translate({fnum(rx)},{fnum(y3 - 13)})">'
        f'<rect x="1.5" y="2.5" width="13" height="11" rx="2.5" fill="none" stroke="{ACCENT_BUTTER}" stroke-width="1.5"/>'
        f'<path d="M4.5 6.3L7 8.3l-2.5 2" fill="none" stroke="{ACCENT_BUTTER}" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"/>'
        f'<line x1="8.5" y1="10.3" x2="11.8" y2="10.3" stroke="{ACCENT_BUTTER}" stroke-width="1.5" stroke-linecap="round"/></g>'
    )
    card.add(learn_icon)
    learn_prefix = "Currently learning: "
    learn_val = " & ".join(cfg.get("currently_learning", ["Node.js", "Backend Development"]))
    w_lp = fonts.measure(learn_prefix, "b500", 15)
    card.add_text(rx + 26, y3, learn_prefix, "b500", 15, TEXT_MUTED)
    card.add_text(rx + 26 + w_lp, y3, learn_val, "b700", 15, ACCENT_BUTTER)

    # --- 4 Real GitHub Stat Cards ---
    stat_y = 314.0
    stat_h = 78.0
    stat_gap = 16.0
    stat_w = (right_w - stat_gap * 3) / 4.0
    stats_items = [
        ("FOLLOWERS", fmt_int(data.followers), ACCENT_TANGERINE),
        ("STARS", fmt_int(data.stars), ACCENT_BUTTER),
        ("REPOSITORIES", fmt_int(data.repos), ACCENT_SAGE),
        ("YEARLY CONTRIBS", fmt_int(data.total_contributions), ACCENT_BLUSH),
    ]
    for idx, (lbl, val, acc) in enumerate(stats_items):
        sx = rx + idx * (stat_w + stat_gap)
        card.add(
            f'<rect x="{fnum(sx)}" y="{fnum(stat_y)}" width="{fnum(stat_w)}" height="{fnum(stat_h)}" rx="13" '
            f'fill="{BG_SURFACE}" stroke="{BORDER_CARD}" stroke-width="1"/>'
        )
        card.add(
            f'<rect x="{fnum(sx + 16)}" y="{fnum(stat_y + 14)}" width="24" height="3" rx="1.5" fill="{acc}"/>'
        )
        card.add_text(sx + 16, stat_y + 46, val, "b800", 26, TEXT_PRIMARY)
        card.add_text(sx + 16, stat_y + 66, lbl, "mono", 10.5, TEXT_MUTED, letter_spacing=0.6)

    # Header CSS animations
    card.add_style(
        f"""
        .spin-ring{{transform-box:view-box;transform-origin:{fnum(cx)}px {fnum(cy)}px;animation:hdrSpin 8s linear infinite;}}
        @keyframes hdrSpin{{from{{transform:rotate(0deg);}}to{{transform:rotate(360deg);}}}}
        .orbit-ring{{transform-box:view-box;transform-origin:{fnum(cx)}px {fnum(cy)}px;animation:hdrOrbit 30s linear infinite;}}
        @keyframes hdrOrbit{{from{{transform:rotate(0deg);}}to{{transform:rotate(360deg);}}}}
        .orbit-upright{{transform-box:fill-box;transform-origin:center;animation:hdrCounter 30s linear infinite;}}
        @keyframes hdrCounter{{from{{transform:rotate(0deg);}}to{{transform:rotate(-360deg);}}}}
        .rad-bar{{animation:radPulse 4.5s ease-in-out infinite;}}
        @keyframes radPulse{{0%,100%{{opacity:0.84;}}50%{{opacity:1;}}}}
        .pulse-dot{{animation:dotGlow 2.4s ease-in-out infinite;}}
        @keyframes dotGlow{{0%,100%{{opacity:1;}}50%{{opacity:0.42;}}}}
        .av-tile{{
          transform-box:fill-box;
          transform-origin:center;
          animation:tileCycle 14s cubic-bezier(.22,1,.36,1) infinite;
          opacity:0;
        }}
        @keyframes tileCycle{{
          0%,34%{{opacity:0;transform:translate(0px,0px) rotate(0deg) scale(1);}}
          41%{{opacity:1;transform:translate(0px,0px) rotate(0deg) scale(1);}}
          55%,62%{{opacity:0;transform:translate(var(--dx),var(--dy)) rotate(var(--r)) scale(0.35);}}
          79%{{opacity:1;transform:translate(0px,0px) rotate(0deg) scale(1);}}
          85%{{opacity:1;transform:translate(0px,0px) rotate(0deg) scale(1);}}
          92%,100%{{opacity:0;transform:translate(0px,0px) rotate(0deg) scale(1);}}
        }}
        .av-photo{{animation:photoCycle 14s ease-in-out infinite;opacity:1;}}
        @keyframes photoCycle{{
          0%,35%{{opacity:1;}}
          42%,84%{{opacity:0;}}
          91%,100%{{opacity:1;}}
        }}
        .scan-sweep{{animation:scanMove 14s ease-in-out infinite;opacity:0;}}
        @keyframes scanMove{{
          0%,8%{{opacity:0;transform:translateX(0px);}}
          12%{{opacity:0.95;transform:translateX(20px);}}
          26%{{opacity:0.95;transform:translateX(235px);}}
          30%,100%{{opacity:0;transform:translateX(260px);}}
        }}
        """
    )
    card.add_reduced_style(
        ".av-tile,.scan-sweep{opacity:0 !important;display:none !important;}\n"
        ".av-photo{opacity:1 !important;}\n"
        ".orbit-ring,.orbit-upright,.spin-ring{transform:none !important;}"
    )

    return card.render()


# ---------------------------------------------------------------------------
# Card 2: About as a Chat App (8 alternating bubbles + bouncing 3-dot typing indicators, 22s loop)
# ---------------------------------------------------------------------------

def render_about_chat(cfg: Dict[str, Any], data: ProfileData, fonts: FontEngine) -> str:
    chat_cfg = cfg["chat"]
    messages = chat_cfg["messages"][:8]
    w = W_FULL

    # Pre-measure every bubble using exact hmtx widths so spacing is mathematically flawless
    pad_x = 40.0
    max_text_w = 640.0
    msg_fs = 15.0
    line_h = 22.0
    cur_y = 92.0
    layouts: List[Dict[str, Any]] = []

    for m in messages:
        is_siva = m["sender"] == "siva"
        font_k = "b700" if is_siva else "b500"
        lines = fonts.wrap(m["text"], font_k, msg_fs, max_text_w, max_lines=3)
        tw = max(fonts.measure(ln, font_k, msg_fs) for ln in lines)
        time_w = fonts.measure(m.get("time", "10:00"), "mono", 10.5)
        bw = max(tw + 44.0, time_w + 64.0)
        if len(lines) == 1:
            bw = tw + time_w + (78.0 if is_siva else 56.0)
            bw = min(bw, max_text_w + 64.0)
        bh = 28.0 + len(lines) * line_h + (8.0 if len(lines) > 1 else 6.0)
        bx = (w - pad_x - bw) if is_siva else pad_x
        layouts.append(
            {
                "sender": m["sender"],
                "is_siva": is_siva,
                "font_k": font_k,
                "lines": lines,
                "time": m.get("time", ""),
                "x": bx,
                "y": cur_y,
                "w": bw,
                "h": bh,
            }
        )
        cur_y += bh + 15.0

    h = int(math.ceil(cur_y + 22.0))
    card = SvgCard(w, h, fonts, static=STATIC_MODE, title=f"About {cfg['name']} — Interactive Chat")

    card.add_def(
        f'<clipPath id="chat-hdr-clip"><rect x="0.5" y="0.5" width="{w - 1}" height="68" rx="{CARD_RADIUS}" ry="{CARD_RADIUS}"/></clipPath>'
    )
    card.add_def('<clipPath id="chat-av-clip"><circle cx="46" cy="35" r="19"/></clipPath>')

    # Top app header bar
    card.add(
        f'<path d="M 18 0.5 H {w - 18} Q {w - 0.5} 0.5 {w - 0.5} 18 V 68 H 0.5 V 18 Q 0.5 0.5 18 0.5 Z" '
        f'fill="{BG_SURFACE}"/>'
    )
    card.add(f'<line x1="1" y1="68" x2="{w - 1}" y2="68" stroke="{BORDER_CARD}" stroke-width="1"/>')

    # Mini circular avatar + online dot
    card.add(
        f'<image href="data:{data.avatar_mime};base64,{data.avatar_b64}" '
        f'x="27" y="16" width="38" height="38" clip-path="url(#chat-av-clip)" preserveAspectRatio="xMidYMid slice"/>'
    )
    card.add(f'<circle cx="46" cy="35" r="19" fill="none" stroke="{BORDER_SUBTLE}" stroke-width="1.2"/>')
    card.add(f'<circle cx="60" cy="49" r="5.5" fill="{ACCENT_SAGE}" stroke="{BG_SURFACE}" stroke-width="2.2"/>')

    card.add_text(78, 32, cfg["name"], "b700", 17, TEXT_PRIMARY)
    # Green tiny dot + subtitle
    card.add(f'<circle cx="82" cy="47" r="3.4" fill="{ACCENT_SAGE}" class="chat-online-dot"/>')
    card.add_text(92, 51, chat_cfg["status"], "mono", 12, TEXT_MUTED)

    # Right header pill
    loc_tag = chat_cfg.get("location_tag", "pondicherry · ist")
    lt_w = fonts.measure(loc_tag, "mono", 11.5) + 24
    lt_x = w - 32 - lt_w
    card.add(
        f'<rect x="{fnum(lt_x)}" y="21" width="{fnum(lt_w)}" height="28" rx="14" '
        f'fill="{BG_ELEVATED}" stroke="{BORDER_CARD}" stroke-width="1"/>'
    )
    card.add_text(lt_x + lt_w / 2, 39, loc_tag, "mono", 11.5, TEXT_MUTED, anchor="middle")

    # 8 alternating bubbles + typing indicators on a 22s loop
    loop_dur = 22.0
    css_parts = [
        ".chat-online-dot{animation:chatPulse 2.2s ease-in-out infinite;}",
        "@keyframes chatPulse{0%,100%{opacity:1;}50%{opacity:0.4;}}",
        "@keyframes dotBounce{0%,60%,100%{transform:translateY(0px);opacity:0.45;}30%{transform:translateY(-4.5px);opacity:1;}}",
        ".td1{animation:dotBounce 0.9s ease-in-out infinite 0s;}",
        ".td2{animation:dotBounce 0.9s ease-in-out infinite 0.16s;}",
        ".td3{animation:dotBounce 0.9s ease-in-out infinite 0.32s;}",
    ]
    rm_parts: List[str] = []

    for idx, b in enumerate(layouts):
        is_siva = b["is_siva"]
        bx, by, bw, bh = b["x"], b["y"], b["w"], b["h"]

        # Schedule across 22s loop: starts immediately with typing indicator at t=0s
        t_type_start = idx * 2.15
        t_msg_in = t_type_start + 0.95
        t_hold_end = 19.9
        t_fade_end = 21.2

        p_ts = (t_type_start / loop_dur) * 100.0
        p_te = (t_msg_in / loop_dur) * 100.0
        p_mi = (t_msg_in / loop_dur) * 100.0
        p_mfull = ((t_msg_in + 0.45) / loop_dur) * 100.0
        p_he = (t_hold_end / loop_dur) * 100.0
        p_fe = (t_fade_end / loop_dur) * 100.0

        # Typing indicator (only in animated mode; hidden in STATIC & reduced-motion)
        if not STATIC_MODE:
            ty_w = 64.0
            ty_h = 34.0
            ty_x = (w - pad_x - ty_w) if is_siva else pad_x
            ty_y = by + (bh - ty_h) / 2.0
            ty_fill = "#2B1E14" if is_siva else BG_ELEVATED
            ty_stroke = ACCENT_TANGERINE if is_siva else BORDER_SUBTLE
            dot_fill = ACCENT_TANGERINE if is_siva else TEXT_MUTED
            card.add(
                f'<g class="chat-typ-{idx}">'
                f'<rect x="{fnum(ty_x)}" y="{fnum(ty_y)}" width="{fnum(ty_w)}" height="{fnum(ty_h)}" rx="17" '
                f'fill="{ty_fill}" stroke="{ty_stroke}" stroke-width="1"/>'
                f'<circle class="td1" cx="{fnum(ty_x + 20)}" cy="{fnum(ty_y + 17)}" r="3.4" fill="{dot_fill}"/>'
                f'<circle class="td2" cx="{fnum(ty_x + 32)}" cy="{fnum(ty_y + 17)}" r="3.4" fill="{dot_fill}"/>'
                f'<circle class="td3" cx="{fnum(ty_x + 44)}" cy="{fnum(ty_y + 17)}" r="3.4" fill="{dot_fill}"/>'
                f'</g>'
            )
            css_parts.append(
                f"@keyframes chatTyp{idx}{{"
                f"0%,{fnum(max(0.0, p_ts - 0.3), 2)}%{{opacity:0;transform:translateY(4px);}}"
                f"{fnum(p_ts + 0.6, 2)}%,{fnum(p_te - 0.5, 2)}%{{opacity:1;transform:translateY(0px);}}"
                f"{fnum(p_te, 2)}%,100%{{opacity:0;transform:translateY(-2px);}}}}"
                f".chat-typ-{idx}{{opacity:0;animation:chatTyp{idx} {fnum(loop_dur)}s ease-in-out infinite;}}"
            )
            rm_parts.append(f".chat-typ-{idx}{{opacity:0 !important;display:none !important;}}")

        # Message bubble
        bg_fill = ACCENT_TANGERINE if is_siva else BG_ELEVATED
        stroke_attr = f' stroke="{BORDER_SUBTLE}" stroke-width="1"' if not is_siva else ""
        text_fill = TEXT_DARK if is_siva else TEXT_PRIMARY
        time_fill = "#4A2508" if is_siva else TEXT_MUTED

        bubble_parts = [f'<g class="chat-msg-{idx}">']
        bubble_parts.append(
            f'<rect x="{fnum(bx)}" y="{fnum(by)}" width="{fnum(bw)}" height="{fnum(bh)}" rx="16"{stroke_attr} fill="{bg_fill}"/>'
        )
        # Subtle corner tail accent
        if is_siva:
            bubble_parts.append(
                f'<path d="M {fnum(bx + bw - 14)} {fnum(by + bh)} L {fnum(bx + bw)} {fnum(by + bh)} '
                f'L {fnum(bx + bw)} {fnum(by + bh - 12)} Z" fill="{bg_fill}"/>'
            )
        else:
            bubble_parts.append(
                f'<path d="M {fnum(bx)} {fnum(by + bh - 12)} L {fnum(bx)} {fnum(by + bh)} '
                f'L {fnum(bx + 14)} {fnum(by + bh)} Z" fill="{bg_fill}"/>'
            )

        for li, ln in enumerate(b["lines"]):
            ly = by + 28.0 + li * line_h
            bubble_parts.append(card.text_el(bx + 18.0, ly, ln, b["font_k"], msg_fs, text_fill))

        # Timestamp + double-check SVG vector for Siva's replies
        tx = bx + bw - (30.0 if is_siva else 14.0)
        ty = by + bh - 12.0
        bubble_parts.append(card.text_el(tx, ty, b["time"], "mono", 10.5, time_fill, anchor="end"))
        if is_siva:
            cx_ck = bx + bw - 24.0
            cy_ck = ty - 7.5
            bubble_parts.append(
                f'<path d="M {fnum(cx_ck)} {fnum(cy_ck + 4)} l 2.4 2.4 l 4.8 -5.2 '
                f'M {fnum(cx_ck + 4.2)} {fnum(cy_ck + 4)} l 2.4 2.4 l 4.8 -5.2" '
                f'fill="none" stroke="#4A2508" stroke-width="1.35" stroke-linecap="round" stroke-linejoin="round"/>'
            )
        bubble_parts.append("</g>")
        card.add("\n".join(bubble_parts))

        if not STATIC_MODE:
            css_parts.append(
                f"@keyframes chatMsg{idx}{{"
                f"0%,{fnum(p_mi, 2)}%{{opacity:0;transform:translateY(10px);}}"
                f"{fnum(p_mfull, 2)}%,{fnum(p_he, 2)}%{{opacity:1;transform:translateY(0px);}}"
                f"{fnum(p_fe, 2)}%,100%{{opacity:0;transform:translateY(-6px);}}}}"
                f".chat-msg-{idx}{{opacity:0;animation:chatMsg{idx} {fnum(loop_dur)}s cubic-bezier(.22,1,.36,1) infinite;}}"
            )
            rm_parts.append(f".chat-msg-{idx}{{opacity:1 !important;transform:none !important;}}")

    card.add_style("\n".join(css_parts))
    card.add_reduced_style("\n".join(rm_parts))
    return card.render()


# ---------------------------------------------------------------------------
# Card 3: Tech Stack (36 tools on 3 tilted 3D counter-rotating rings with glossy cream balls)
# ---------------------------------------------------------------------------

def render_tech_stack(cfg: Dict[str, Any], fonts: FontEngine, icons: Dict[str, Any]) -> str:
    w, h = W_FULL, 714
    card = SvgCard(w, h, fonts, static=STATIC_MODE, title=f"{cfg['name']} — 3D Orbital Tech Stack")

    # Header bar inside card
    card.add_text(36, 44, "TECH STACK", "b800", 22, TEXT_PRIMARY, letter_spacing=0.4)
    card.add_text(
        186,
        43,
        "36 tools on 3 counter-rotating 3D orbital rings",
        "mono",
        12.5,
        TEXT_MUTED,
    )

    # Top-right explicit separation legend: Core Skills vs Currently Learning
    leg_learn = "CURRENTLY LEARNING"
    leg_core = "CORE SKILLS & TOOLS"
    lw_learn = fonts.measure(leg_learn, "mono", 10.5, letter_spacing=0.6) + 28
    lw_core = fonts.measure(leg_core, "mono", 10.5, letter_spacing=0.6) + 28
    lx_learn = w - 36 - lw_learn
    lx_core = lx_learn - 12 - lw_core

    card.add(
        f'<rect x="{fnum(lx_core)}" y="24" width="{fnum(lw_core)}" height="24" rx="12" '
        f'fill="{BG_SURFACE}" stroke="{BORDER_SUBTLE}" stroke-width="1"/>'
        f'<circle cx="{fnum(lx_core + 12)}" cy="36" r="3.5" fill="{ACCENT_TANGERINE}"/>'
    )
    card.add_text(lx_core + 21, 40, leg_core, "mono", 10.5, TEXT_PRIMARY, letter_spacing=0.6)

    card.add(
        f'<rect x="{fnum(lx_learn)}" y="24" width="{fnum(lw_learn)}" height="24" rx="12" '
        f'fill="#231E12" stroke="{ACCENT_BUTTER}" stroke-width="1" stroke-dasharray="3 2"/>'
        f'<circle cx="{fnum(lx_learn + 12)}" cy="36" r="3.5" fill="{ACCENT_BUTTER}"/>'
    )
    card.add_text(lx_learn + 21, 40, leg_learn, "mono", 10.5, ACCENT_BUTTER, letter_spacing=0.6)

    # Shared glossy cream 3D ball gradients & shadow definitions
    card.add_def(
        """
        <radialGradient id="cream-ball" cx="34%" cy="28%" r="68%" fx="30%" fy="24%">
          <stop offset="0%" stop-color="#FFFFFF"/>
          <stop offset="40%" stop-color="#F6F1E8"/>
          <stop offset="76%" stop-color="#D7CEC0"/>
          <stop offset="100%" stop-color="#B7AD9E"/>
        </radialGradient>
        <radialGradient id="ball-shadow" cx="50%" cy="50%" r="50%">
          <stop offset="0%" stop-color="#000000" stop-opacity="0.58"/>
          <stop offset="65%" stop-color="#000000" stop-opacity="0.22"/>
          <stop offset="100%" stop-color="#000000" stop-opacity="0"/>
        </radialGradient>
        <linearGradient id="rim-shade" x1="0%" y1="0%" x2="100%" y2="100%">
          <stop offset="0%" stop-color="#FFFFFF" stop-opacity="0.85"/>
          <stop offset="50%" stop-color="#D6CCBD" stop-opacity="0.2"/>
          <stop offset="100%" stop-color="#7D7366" stop-opacity="0.72"/>
        </linearGradient>
        """
    )

    rings = cfg["tech_rings"][:3]
    ring_cys = [166.0, 344.0, 522.0]
    cx = 640.0
    rx = 515.0
    ry = 36.0
    n_samples = 48  # smooth elliptical SMIL orbit

    # Build reusable <g id="ball-..."> defs for all 36 tools
    for r_idx, ring in enumerate(rings):
        is_learning = bool(ring.get("learning", False))
        for i_idx, item in enumerate(ring["items"]):
            slug = item["icon"]
            label = item["label"]
            ic = icons.get(slug) or icons["globe"]
            ic_color = brand_color_on_cream("#" + ic["hex"])
            ball_id = f"ball-{r_idx}-{i_idx}"
            card.track("mono", label)

            learn_halo = (
                f'<circle cx="0" cy="0" r="24.2" fill="none" stroke="{ACCENT_BUTTER}" '
                f'stroke-width="1.35" stroke-dasharray="3.5 3" opacity="0.85"/>'
                if is_learning
                else ""
            )
            lbl_fill = ACCENT_BUTTER if is_learning else TEXT_PRIMARY
            ball_def = (
                f'<g id="{ball_id}">'
                # Ground drop shadow
                f'<ellipse cx="0" cy="24.5" rx="16" ry="4.8" fill="url(#ball-shadow)"/>'
                f'{learn_halo}'
                # Glossy cream 3D sphere
                f'<circle cx="0" cy="0" r="21" fill="url(#cream-ball)" stroke="url(#rim-shade)" stroke-width="1.2"/>'
                # Bottom warm rim reflection
                f'<path d="M -13 13 A 18 18 0 0 0 13 13" fill="none" stroke="#F8F3EA" stroke-width="1.1" opacity="0.5"/>'
                # Specular highlight
                f'<ellipse cx="-6.8" cy="-8.2" rx="7.2" ry="4.2" transform="rotate(-28 -6.8 -8.2)" fill="#FFFFFF" opacity="0.72"/>'
                # Brand logo
                f'{card.icon_group(icons, slug, -9.8, -9.8, 19.6, fill=ic_color)}'
                # Crisp mono label beneath ball
                f'{card.text_el(0, 34.5, label, "mono", 9.6, lbl_fill, anchor="middle")}'
                f'</g>'
            )
            card.add_def(ball_def)

    # Render each of the 3 tilted 3D orbital rings
    for r_idx, ring in enumerate(rings):
        cy = ring_cys[r_idx]
        ring_color = ring["color"]
        direction = 1 if ring.get("direction", 1) >= 0 else -1
        dur = float(ring.get("duration", 28))
        is_learning = bool(ring.get("learning", False))
        items = ring["items"]
        count = len(items)

        # Ring title in small coloured mono text centered above each ring (with generous vertical clearance)
        title = ring["title"]
        title_y = cy - 70.0
        tw = fonts.measure(title, "mono", 11.5, letter_spacing=1.2)
        card.add(
            f'<line x1="{fnum(cx - tw / 2 - 44)}" y1="{fnum(title_y - 4)}" '
            f'x2="{fnum(cx - tw / 2 - 12)}" y2="{fnum(title_y - 4)}" stroke="{ring_color}" stroke-width="1" opacity="0.45"/>'
        )
        card.add(
            f'<line x1="{fnum(cx + tw / 2 + 12)}" y1="{fnum(title_y - 4)}" '
            f'x2="{fnum(cx + tw / 2 + 44)}" y2="{fnum(title_y - 4)}" stroke="{ring_color}" stroke-width="1" opacity="0.45"/>'
        )
        card.add_text(cx, title_y, title, "mono", 11.5, ring_color, anchor="middle", letter_spacing=1.2)

        dash_attr = ' stroke-dasharray="6 6"' if is_learning else ""

        # Subtle center glowing disc & back half of the orbital ring
        card.add(
            f'<ellipse cx="{fnum(cx)}" cy="{fnum(cy)}" rx="{fnum(rx * 0.86)}" ry="{fnum(ry * 0.62)}" '
            f'fill="{ring_color}" opacity="0.035"/>'
        )
        # Back half arc of ellipse (top curve: from left to right via upper arc)
        card.add(
            f'<path d="M {fnum(cx - rx)} {fnum(cy)} A {fnum(rx)} {fnum(ry)} 0 0 1 {fnum(cx + rx)} {fnum(cy)}" '
            f'fill="none" stroke="{ring_color}" stroke-width="1.3" opacity="0.28"{dash_attr}/>'
        )

        # Prepare back-layer & front-layer balls for true 3D occlusion
        back_layer: List[str] = ['<g class="ring-back">']
        front_layer: List[str] = ['<g class="ring-front">']

        if STATIC_MODE:
            # Place balls statically sorted by depth (sin(angle)) so front overlaps back naturally
            placed = []
            for i_idx in range(count):
                ang = (2.0 * math.pi * i_idx) / count + (r_idx * 0.27)
                px = cx + math.cos(ang) * rx
                py = cy + math.sin(ang) * ry
                depth = (math.sin(ang) + 1.0) * 0.5  # 0 (far back) .. 1 (closest front)
                sc = 0.66 + 0.44 * depth
                op = 0.44 + 0.56 * depth
                placed.append((depth, i_idx, px, py, sc, op))
            placed.sort(key=lambda t: t[0])
            for depth, i_idx, px, py, sc, op in placed:
                ball_id = f"ball-{r_idx}-{i_idx}"
                elem = (
                    f'<g transform="translate({fnum(px, 1)},{fnum(py, 1)}) scale({fnum(sc, 3)})" opacity="{fnum(op, 2)}">'
                    f'<use href="#{ball_id}"/></g>'
                )
                if depth < 0.5:
                    back_layer.append(elem)
                else:
                    front_layer.append(elem)
        else:
            # SMIL translate + scale + opacity with front/back half visibility split
            key_times = ";".join(fnum(k / n_samples, 4) for k in range(n_samples + 1))
            for i_idx in range(count):
                ball_id = f"ball-{r_idx}-{i_idx}"
                phase0 = (2.0 * math.pi * i_idx) / count + (r_idx * 0.25)

                pos_vals: List[str] = []
                sc_vals: List[str] = []
                op_back_vals: List[str] = []
                op_front_vals: List[str] = []

                for k in range(n_samples + 1):
                    t = k / n_samples
                    ang = phase0 + direction * 2.0 * math.pi * t
                    px = cx + math.cos(ang) * rx
                    py = cy + math.sin(ang) * ry
                    s_val = math.sin(ang)
                    depth = (s_val + 1.0) * 0.5  # 0 back .. 1 front
                    sc = 0.65 + 0.46 * depth
                    base_op = 0.42 + 0.58 * depth

                    pos_vals.append(f"{fnum(px, 1)} {fnum(py, 1)}")
                    sc_vals.append(fnum(sc, 3))
                    if s_val <= 0.0:
                        op_back_vals.append(fnum(base_op, 2))
                        op_front_vals.append("0")
                    else:
                        op_back_vals.append("0")
                        op_front_vals.append(fnum(base_op, 2))

                p_str = ";".join(pos_vals)
                s_str = ";".join(sc_vals)
                ob_str = ";".join(op_back_vals)
                of_str = ";".join(op_front_vals)

                # Initial resting frame (for reduced-motion / static snapshot)
                x0 = cx + math.cos(phase0) * rx
                y0 = cy + math.sin(phase0) * ry
                d0 = (math.sin(phase0) + 1.0) * 0.5
                sc0 = 0.65 + 0.46 * d0
                op0 = 0.42 + 0.58 * d0
                b_init = op0 if math.sin(phase0) <= 0 else 0.0
                f_init = op0 if math.sin(phase0) > 0 else 0.0

                back_layer.append(
                    f'<g transform="translate({fnum(x0, 1)},{fnum(y0, 1)})" opacity="{fnum(b_init, 2)}">'
                    f'<animateTransform attributeName="transform" type="translate" dur="{fnum(dur)}s" '
                    f'repeatCount="indefinite" values="{p_str}" keyTimes="{key_times}"/>'
                    f'<animate attributeName="opacity" dur="{fnum(dur)}s" repeatCount="indefinite" '
                    f'calcMode="discrete" values="{ob_str}" keyTimes="{key_times}"/>'
                    f'<g transform="scale({fnum(sc0, 3)})">'
                    f'<animateTransform attributeName="transform" type="scale" dur="{fnum(dur)}s" '
                    f'repeatCount="indefinite" values="{s_str}" keyTimes="{key_times}"/>'
                    f'<use href="#{ball_id}"/></g></g>'
                )
                front_layer.append(
                    f'<g transform="translate({fnum(x0, 1)},{fnum(y0, 1)})" opacity="{fnum(f_init, 2)}">'
                    f'<animateTransform attributeName="transform" type="translate" dur="{fnum(dur)}s" '
                    f'repeatCount="indefinite" values="{p_str}" keyTimes="{key_times}"/>'
                    f'<animate attributeName="opacity" dur="{fnum(dur)}s" repeatCount="indefinite" '
                    f'calcMode="discrete" values="{of_str}" keyTimes="{key_times}"/>'
                    f'<g transform="scale({fnum(sc0, 3)})">'
                    f'<animateTransform attributeName="transform" type="scale" dur="{fnum(dur)}s" '
                    f'repeatCount="indefinite" values="{s_str}" keyTimes="{key_times}"/>'
                    f'<use href="#{ball_id}"/></g></g>'
                )

        back_layer.append("</g>")
        front_layer.append("</g>")

        # 1) Back-half balls drawn BEHIND the tilted 3D mid-plane
        card.add("\n".join(back_layer))

        # 2) Subtle central orbital belt / front arc separating back from front depth!
        card.add(
            f'<ellipse cx="{fnum(cx)}" cy="{fnum(cy)}" rx="{fnum(rx * 0.72)}" ry="{fnum(ry * 0.34)}" '
            f'fill="{BG_CARD}" fill-opacity="0.58" stroke="{ring_color}" stroke-width="0.9" stroke-opacity="0.22"/>'
        )
        card.add(
            f'<path d="M {fnum(cx + rx)} {fnum(cy)} A {fnum(rx)} {fnum(ry)} 0 0 1 {fnum(cx - rx)} {fnum(cy)}" '
            f'fill="none" stroke="{ring_color}" stroke-width="2" opacity="0.62"{dash_attr}/>'
        )

        # 3) Front-half balls drawn IN FRONT (brighter & larger)
        card.add("\n".join(front_layer))

    # --- Bottom clear honesty summary strip separating Top Skills vs Currently Learning ---
    card.add(f'<line x1="36" y1="612" x2="{w - 36}" y2="612" stroke="{BORDER_CARD}" stroke-width="1"/>')

    top_skills_txt = " · ".join(cfg.get("top_skills", []))
    learn_txt = " · ".join(cfg.get("currently_learning", ["Node.js", "Backend Development"]))

    card.add(
        f'<rect x="36" y="626" width="96" height="22" rx="6" fill="#251A12" stroke="{ACCENT_TANGERINE}" stroke-width="0.9"/>'
    )
    card.add_text(84, 641, "TOP SKILLS", "mono", 10.5, ACCENT_TANGERINE, anchor="middle", letter_spacing=0.6)
    card.add_text(146, 641, top_skills_txt, "b500", 13.2, TEXT_PRIMARY)

    card.add(
        f'<rect x="36" y="660" width="96" height="22" rx="6" fill="#231E12" stroke="{ACCENT_BUTTER}" stroke-width="0.9" stroke-dasharray="3 2"/>'
    )
    card.add_text(84, 675, "LEARNING", "mono", 10.5, ACCENT_BUTTER, anchor="middle", letter_spacing=0.6)
    card.add_text(146, 675, f"{learn_txt}  (actively studying — marked separately above)", "b500", 13.2, ACCENT_BUTTER)

    return card.render()


# ---------------------------------------------------------------------------
# Card 4a: GitHub Stats (Isometric 3D bars + flipping gold 3D rank coin, 630px half card)
# ---------------------------------------------------------------------------

def compute_github_rank(data: ProfileData) -> Tuple[str, str]:
    """Compute honest GitHub rank tier (S, A+, A, A-, B+, B) from real metrics."""
    score = (
        min(48.0, data.total_contributions / 16.0)
        + min(24.0, data.prs * 0.45)
        + min(12.0, data.repos * 1.4)
        + min(10.0, data.stars * 1.2)
        + min(6.0, data.followers * 1.2)
    )
    if score >= 88:
        return "S", "Top Tier"
    if score >= 74:
        return "A+", "Outstanding"
    if score >= 60:
        return "A", "Active Builder"
    if score >= 45:
        return "A-", "Consistent"
    if score >= 28:
        return "B+", "Rising Dev"
    return "B", "Getting Started"


def render_github_stats(cfg: Dict[str, Any], data: ProfileData, fonts: FontEngine) -> str:
    w, h = W_HALF, 434
    card = SvgCard(w, h, fonts, static=STATIC_MODE, title=f"{cfg['name']} — GitHub Stats")

    # Header
    card.add_text(28, 42, "GITHUB STATS", "b800", 20, TEXT_PRIMARY, letter_spacing=0.4)
    card.add_text(28, 62, f"@{data.username} · log-scaled 3D metrics", "mono", 11.5, TEXT_MUTED)
    if data.is_sample:
        add_sample_badge(card, w - 26, 40)

    # Metrics (use exact Commits when GraphQL provides it; otherwise real Yearly Contribs honestly)
    first_lbl = "Commits" if data.commits is not None else "Contribs"
    first_val = data.commits if data.commits is not None else data.total_contributions
    metrics = [
        (first_lbl, first_val, ACCENT_TANGERINE),
        ("PRs", data.prs, ACCENT_BUTTER),
        ("Repos", data.repos, ACCENT_SAGE),
        ("Stars", data.stars, ACCENT_BLUSH),
        ("Follow", data.followers, ACCENT_APRICOT),
        ("Issues", data.issues, "#D98C6C"),
    ]

    # Isometric 3D floor platform under the 6 bars
    floor_y = 338.0
    card.add(
        f'<polygon points="24,{fnum(floor_y + 10)} 62,{fnum(floor_y - 18)} 430,{fnum(floor_y - 18)} 394,{fnum(floor_y + 10)}" '
        f'fill="#14161B" stroke="{BORDER_CARD}" stroke-width="1"/>'
    )
    # Subtle isometric gridlines on floor
    for gx in range(86, 406, 56):
        card.add(
            f'<line x1="{gx}" y1="{fnum(floor_y - 18)}" x2="{gx - 34}" y2="{fnum(floor_y + 10)}" '
            f'stroke="{BORDER_CARD}" stroke-width="0.8" opacity="0.7"/>'
        )
    card.add(
        f'<line x1="43" y1="{fnum(floor_y - 4)}" x2="412" y2="{fnum(floor_y - 4)}" '
        f'stroke="{BORDER_CARD}" stroke-width="0.8" opacity="0.7"/>'
    )

    max_log = max(math.log10(v + 1) for _, v, _ in metrics)
    max_log = max(max_log, 1.0)
    bar_max_h = 192.0
    hw = 17.5
    iso_y = 9.0
    x_positions = [64, 126, 188, 250, 312, 374]

    css_parts = []
    rm_parts = []

    for idx, ((lbl, val, col), bx) in enumerate(zip(metrics, x_positions)):
        if val <= 0:
            bh = 16.0
        else:
            bh = 34.0 + ((math.log10(val + 1) / max_log) ** 0.85) * (bar_max_h - 34.0)

        top_col = lighten_hex(col, 0.22)
        left_col = col
        right_col = darken_hex(col, 0.66)

        y0 = floor_y - 4.0
        yt = y0 - bh
        delay = 0.05 + idx * 0.07

        # Top cap diamond + left face + right face
        top_pts = f"{fnum(bx)},{fnum(yt - iso_y)} {fnum(bx + hw)},{fnum(yt)} {fnum(bx)},{fnum(yt + iso_y)} {fnum(bx - hw)},{fnum(yt)}"
        left_pts = f"{fnum(bx - hw)},{fnum(yt)} {fnum(bx)},{fnum(yt + iso_y)} {fnum(bx)},{fnum(y0 + iso_y)} {fnum(bx - hw)},{fnum(y0)}"
        right_pts = f"{fnum(bx)},{fnum(yt + iso_y)} {fnum(bx + hw)},{fnum(yt)} {fnum(bx + hw)},{fnum(y0)} {fnum(bx)},{fnum(y0 + iso_y)}"

        # Floor contact shadow
        card.add(
            f'<polygon points="{fnum(bx - hw - 3)},{fnum(y0 + 2)} {fnum(bx)},{fnum(y0 + iso_y + 4)} '
            f'{fnum(bx + hw + 5)},{fnum(y0 + 1)} {fnum(bx + 2)},{fnum(y0 - iso_y + 3)}" fill="#07080A" opacity="0.65"/>'
        )
        # Rising 3D bar
        card.add(
            f'<g class="iso-bar" style="transform-origin:{fnum(bx)}px {fnum(y0 + iso_y)}px;animation-delay:{fnum(delay)}s">'
            f'<polygon points="{left_pts}" fill="{left_col}"/>'
            f'<polygon points="{right_pts}" fill="{right_col}"/>'
            f'<polygon points="{top_pts}" fill="{top_col}" stroke="#FFF7EA" stroke-opacity="0.28" stroke-width="0.7"/>'
            f'</g>'
        )
        # Value popping on top of bar
        val_str = fmt_int(val)
        card.add(
            f'<g class="iso-val" style="animation-delay:{fnum(delay + 0.22)}s">'
            f'{card.text_el(bx, yt - iso_y - 9, val_str, "b800", 14.5, TEXT_PRIMARY, anchor="middle")}'
            f'</g>'
        )
        # Metric label cleanly below floor
        card.add_text(bx, floor_y + 32, lbl, "mono", 10.8, TEXT_MUTED, anchor="middle")

    # Vertical hairline separating bars from Gold 3D Rank Coin
    card.add(f'<line x1="436" y1="86" x2="436" y2="386" stroke="{BORDER_CARD}" stroke-width="1" stroke-dasharray="3 5"/>')

    # --- Gold 3D Rank Coin (flips every 6s) ---
    rank_letter, rank_sub = compute_github_rank(data)
    ccx, ccy = 532.0, 206.0
    cr = 62.0

    card.add_def(
        """
        <radialGradient id="gold-face" cx="35%" cy="28%" r="72%">
          <stop offset="0%" stop-color="#FFF5C8"/>
          <stop offset="35%" stop-color="#FFD45C"/>
          <stop offset="76%" stop-color="#D49222"/>
          <stop offset="100%" stop-color="#8C580B"/>
        </radialGradient>
        <linearGradient id="gold-rim" x1="0%" y1="0%" x2="100%" y2="100%">
          <stop offset="0%" stop-color="#FFF0B0"/>
          <stop offset="50%" stop-color="#C98818"/>
          <stop offset="100%" stop-color="#6B4105"/>
        </linearGradient>
        <radialGradient id="coin-aura" cx="50%" cy="50%" r="50%">
          <stop offset="0%" stop-color="#FFD45C" stop-opacity="0.22"/>
          <stop offset="100%" stop-color="#FFD45C" stop-opacity="0"/>
        </radialGradient>
        """
    )

    card.add(f'<circle cx="{fnum(ccx)}" cy="{fnum(ccy)}" r="88" fill="url(#coin-aura)"/>')
    # Pedestal shadow beneath coin
    card.add(f'<ellipse cx="{fnum(ccx)}" cy="{fnum(ccy + 78)}" rx="44" ry="8" fill="#060708" opacity="0.72"/>')

    coin_g = [f'<g class="rank-coin" style="transform-origin:{fnum(ccx)}px {fnum(ccy)}px">']
    # 3D rim edge depth offset
    coin_g.append(f'<circle cx="{fnum(ccx + 4)}" cy="{fnum(ccy + 3)}" r="{fnum(cr)}" fill="#7A4B08"/>')
    coin_g.append(f'<circle cx="{fnum(ccx)}" cy="{fnum(ccy)}" r="{fnum(cr)}" fill="url(#gold-face)" stroke="url(#gold-rim)" stroke-width="3.2"/>')
    coin_g.append(f'<circle cx="{fnum(ccx)}" cy="{fnum(ccy)}" r="{fnum(cr - 9)}" fill="none" stroke="#6E4409" stroke-width="1.2" stroke-dasharray="4 3" opacity="0.65"/>')
    # Specular crescent
    coin_g.append(
        f'<path d="M {fnum(ccx - 36)} {fnum(ccy - 26)} A 46 46 0 0 1 {fnum(ccx + 28)} {fnum(ccy - 36)}" '
        f'fill="none" stroke="#FFFFFF" stroke-width="3.2" stroke-linecap="round" opacity="0.58"/>'
    )
    # Engraved rank text with subtle emboss shadow
    coin_g.append(card.text_el(ccx, ccy - 26, "RANK", "mono", 10, "#5C3706", anchor="middle", letter_spacing=1.5))
    coin_g.append(card.text_el(ccx + 1.5, ccy + 20.5, rank_letter, "b800", 52, "#FFF4C4", anchor="middle", opacity=0.55))
    coin_g.append(card.text_el(ccx, ccy + 19, rank_letter, "b800", 52, "#3C2202", anchor="middle"))
    coin_g.append(card.text_el(ccx, ccy + 40, "GITHUB", "mono", 9.5, "#5C3706", anchor="middle", letter_spacing=1.4))
    coin_g.append("</g>")
    card.add("\n".join(coin_g))

    # Coin caption & account age summary
    card.add_text(ccx, 314, rank_sub, "b700", 14.5, ACCENT_BUTTER, anchor="middle")
    card.add_text(ccx, 336, f"{data.account_years:.1f} yrs on GitHub", "mono", 11, TEXT_MUTED, anchor="middle")
    card.add_text(ccx, 356, f"{fmt_int(data.total_contributions)} yearly contribs", "mono", 11, TEXT_MUTED, anchor="middle")

    # Bottom caption strip
    card.add(f'<line x1="28" y1="392" x2="{w - 28}" y2="392" stroke="{BORDER_CARD}" stroke-width="1"/>')
    src_note = "Live GitHub GraphQL metrics" if data.data_source == "graphql" else "Live public GitHub metrics"
    if data.is_sample:
        src_note = "Sample fallback metrics (offline)"
    card.add_text(28, 414, src_note, "mono", 10.8, TEXT_MUTED)
    card.add_text(w - 28, 414, f"joined {data.created_at[:4]}", "mono", 10.8, ACCENT_TANGERINE, anchor="end")

    css_parts.append(
        """
        .iso-bar{
          transform:scaleY(0.05);
          animation:barGrow 0.72s cubic-bezier(.22,1,.36,1) forwards;
        }
        @keyframes barGrow{
          0%{transform:scaleY(0.05);opacity:0.55;}
          100%{transform:scaleY(1);opacity:1;}
        }
        .iso-val{
          opacity:0;
          transform:translateY(8px);
          animation:valPop 0.42s cubic-bezier(.22,1,.36,1) forwards;
        }
        @keyframes valPop{
          0%{opacity:0;transform:translateY(8px);}
          100%{opacity:1;transform:translateY(0px);}
        }
        .rank-coin{
          animation:coinFlip 6s ease-in-out infinite;
        }
        @keyframes coinFlip{
          0%,70%{transform:scaleX(1) translateY(0px);}
          76%{transform:scaleX(0.05) translateY(-4px);}
          82%{transform:scaleX(-1) translateY(-5px);}
          88%{transform:scaleX(0.05) translateY(-4px);}
          94%,100%{transform:scaleX(1) translateY(0px);}
        }
        """
    )
    rm_parts.append(
        ".iso-bar{transform:scaleY(1) !important;opacity:1 !important;}\n"
        ".iso-val{opacity:1 !important;transform:none !important;}\n"
        ".rank-coin{transform:none !important;}"
    )

    card.add_style("\n".join(css_parts))
    card.add_reduced_style("\n".join(rm_parts))
    return card.render()


# ---------------------------------------------------------------------------
# Card 4b: Most Used Languages (Tilted 3D donut with extruded front walls + lifting top slice)
# ---------------------------------------------------------------------------

def _ellipse_pt(cx: float, cy: float, rx: float, ry: float, ang: float) -> Tuple[float, float]:
    return cx + math.cos(ang) * rx, cy + math.sin(ang) * ry


def _donut_top_path(cx: float, cy: float, rx_o: float, ry_o: float, rx_i: float, ry_i: float, a0: float, a1: float) -> str:
    large = 1 if (a1 - a0) > math.pi else 0
    ox0, oy0 = _ellipse_pt(cx, cy, rx_o, ry_o, a0)
    ox1, oy1 = _ellipse_pt(cx, cy, rx_o, ry_o, a1)
    ix1, iy1 = _ellipse_pt(cx, cy, rx_i, ry_i, a1)
    ix0, iy0 = _ellipse_pt(cx, cy, rx_i, ry_i, a0)
    return (
        f"M {fnum(ox0)} {fnum(oy0)} "
        f"A {fnum(rx_o)} {fnum(ry_o)} 0 {large} 1 {fnum(ox1)} {fnum(oy1)} "
        f"L {fnum(ix1)} {fnum(iy1)} "
        f"A {fnum(rx_i)} {fnum(ry_i)} 0 {large} 0 {fnum(ix0)} {fnum(iy0)} Z"
    )


def _extruded_wall_path(cx: float, cy: float, rx: float, ry: float, dz: float, a0: float, a1: float) -> str:
    large = 1 if (a1 - a0) > math.pi else 0
    x0, y0 = _ellipse_pt(cx, cy, rx, ry, a0)
    x1, y1 = _ellipse_pt(cx, cy, rx, ry, a1)
    return (
        f"M {fnum(x0)} {fnum(y0)} "
        f"A {fnum(rx)} {fnum(ry)} 0 {large} 1 {fnum(x1)} {fnum(y1)} "
        f"L {fnum(x1)} {fnum(y1 + dz)} "
        f"A {fnum(rx)} {fnum(ry)} 0 {large} 0 {fnum(x0)} {fnum(y0 + dz)} Z"
    )


def _clip_angle_interval(a0: float, a1: float, lo: float, hi: float) -> List[Tuple[float, float]]:
    """Return sub-intervals of [a0, a1] overlapping [lo + 2kpi, hi + 2kpi]."""
    out: List[Tuple[float, float]] = []
    two_pi = 2.0 * math.pi
    for k in (-1, 0, 1, 2):
        s = max(a0, lo + k * two_pi)
        e = min(a1, hi + k * two_pi)
        if e - s > 0.01:
            out.append((s, e))
    return out


def render_languages(cfg: Dict[str, Any], data: ProfileData, fonts: FontEngine) -> str:
    w, h = W_HALF, 434
    card = SvgCard(w, h, fonts, static=STATIC_MODE, title=f"{cfg['name']} — Most Used Languages")

    custom_langs = cfg.get("custom_languages") or []
    use_custom = len(custom_langs) > 0

    card.add_text(28, 42, "MOST USED LANGUAGES", "b800", 20, TEXT_PRIMARY, letter_spacing=0.4)
    sub_txt = "core stack distribution · tilted 3D donut" if use_custom else "real repository bytes · tilted 3D donut"
    card.add_text(28, 62, sub_txt, "mono", 11.5, TEXT_MUTED)
    if data.is_sample and not use_custom:
        add_sample_badge(card, w - 26, 40)

    if use_custom:
        total_pct = max(0.001, sum(float(item["pct"]) for item in custom_langs))
        langs_entries = [
            (
                str(item["name"]),
                float(item["pct"]) / total_pct,
                float(item["pct"]),
                str(item.get("tag", "")),
            )
            for item in custom_langs[:6]
        ]
        total_bytes = 0
    else:
        langs = list(data.languages)
        if not langs:
            langs = [("No public code yet", 1)]
        if len(langs) > 6:
            top5 = langs[:5]
            other_sum = sum(v for _, v in langs[5:])
            langs = top5 + [("Other", other_sum)]
        total_bytes = max(1, sum(v for _, v in langs))
        langs_entries = [
            (lname, bsize / total_bytes, (bsize / total_bytes) * 100.0, fmt_bytes(bsize))
            for lname, bsize in langs
        ]

    cx, cy = 204.0, 214.0
    rx_o, ry_o = 136.0, 74.0
    rx_i, ry_i = 68.0, 37.0
    dz = 30.0

    # Ambient contact shadow beneath donut
    card.add_def(
        '<radialGradient id="donut-sh" cx="50%" cy="50%" r="50%">'
        '<stop offset="0%" stop-color="#000000" stop-opacity="0.62"/>'
        '<stop offset="72%" stop-color="#000000" stop-opacity="0.22"/>'
        '<stop offset="100%" stop-color="#000000" stop-opacity="0"/>'
        '</radialGradient>'
    )
    card.add(f'<ellipse cx="{fnum(cx)}" cy="{fnum(cy + dz + 14)}" rx="146" ry="72" fill="url(#donut-sh)"/>')

    # Compute slice angle spans starting at angle 0.08*pi (so top language sits proudly in the front-bottom!)
    slices = []
    cur_ang = 0.08 * math.pi
    for idx, (lname, frac, disp_pct, sub_lbl) in enumerate(langs_entries):
        span = max(0.06, frac * 2.0 * math.pi)
        col = LANG_PALETTE[idx % len(LANG_PALETTE)]
        slices.append(
            {
                "idx": idx,
                "name": lname,
                "sub_lbl": sub_lbl,
                "pct": disp_pct,
                "a0": cur_ang,
                "a1": cur_ang + span,
                "col": col,
                "wall_col": darken_hex(col, 0.62),
                "inner_col": darken_hex(col, 0.44),
            }
        )
        cur_ang += span
    # Close exact full circle cleanly
    if slices:
        slices[-1]["a1"] = slices[0]["a0"] + 2.0 * math.pi

    # Sort rendering order: back slices first, front slices last, top language (idx=0) drawn last so its lift looks crisp!
    def slice_depth_key(s: Dict[str, Any]) -> Tuple[int, float]:
        mid = 0.5 * (s["a0"] + s["a1"])
        # Put idx 0 last so when it lifts up on loop it overlaps neighbors cleanly!
        return (1 if s["idx"] == 0 else 0, math.sin(mid))

    ordered_slices = sorted(slices, key=slice_depth_key)

    for s in ordered_slices:
        idx = s["idx"]
        a0, a1 = s["a0"], s["a1"]
        col = s["col"]
        wall_col = s["wall_col"]
        inner_col = s["inner_col"]

        cls = "donut-top-slice" if idx == 0 else "donut-slice"
        delay = 0.04 + idx * 0.09
        parts = [f'<g class="{cls}" style="animation-delay:{fnum(delay)}s">']

        # 1) Inner hole back wall visible across [pi, 2*pi]
        for s0, s1 in _clip_angle_interval(a0, a1, math.pi, 2.0 * math.pi):
            parts.append(f'<path d="{_extruded_wall_path(cx, cy, rx_i, ry_i, dz, s0, s1)}" fill="{inner_col}"/>')

        # 2) Outer front extruded wall visible across [0, pi]
        for s0, s1 in _clip_angle_interval(a0, a1, 0.0, math.pi):
            parts.append(f'<path d="{_extruded_wall_path(cx, cy, rx_o, ry_o, dz, s0, s1)}" fill="{wall_col}"/>')

        # 3) Top flat elliptical ring sector
        parts.append(
            f'<path d="{_donut_top_path(cx, cy, rx_o, ry_o, rx_i, ry_i, a0, a1)}" '
            f'fill="{col}" stroke="{BG_CARD}" stroke-width="1.2" stroke-linejoin="round"/>'
        )
        parts.append("</g>")
        card.add("\n".join(parts))

    # Center callout inside donut hole
    top_lang = slices[0]
    card.add_text(cx, cy + 4, f"{top_lang['pct']:.1f}%", "b800", 22, TEXT_PRIMARY, anchor="middle")
    card.add_text(cx, cy + 21, fonts.truncate(top_lang["name"], "mono", 10.5, 110), "mono", 10.5, top_lang["col"], anchor="middle")

    # Right-side percentage legend
    leg_x = 376.0
    leg_w = w - 28.0 - leg_x
    row_h = min(52.0, 278.0 / max(1, len(slices)))
    start_y = 216.0 - (len(slices) * row_h) / 2.0 + 14.0

    for idx, s in enumerate(slices):
        ry_row = start_y + idx * row_h
        col = s["col"]
        pct_str = f"{s['pct']:.1f}%"
        name_tr = fonts.truncate(s["name"], "b700", 14.5, leg_w - 78)

        card.add(f'<rect x="{fnum(leg_x)}" y="{fnum(ry_row - 10)}" width="11" height="11" rx="3.2" fill="{col}"/>')
        card.add_text(leg_x + 19, ry_row, name_tr, "b700", 14.5, TEXT_PRIMARY)
        card.add_text(leg_x + leg_w, ry_row, pct_str, "mono", 13, col, anchor="end")

        # Slim bar + byte total underneath
        bar_y = ry_row + 10.0
        bar_w = leg_w - 64.0
        fill_w = max(4.0, bar_w * (s["pct"] / 100.0))
        card.add(f'<rect x="{fnum(leg_x + 19)}" y="{fnum(bar_y)}" width="{fnum(bar_w - 19)}" height="5" rx="2.5" fill="#1C1E24"/>')
        card.add(f'<rect x="{fnum(leg_x + 19)}" y="{fnum(bar_y)}" width="{fnum(min(bar_w - 19, fill_w))}" height="5" rx="2.5" fill="{col}"/>')
        card.add_text(leg_x + leg_w, bar_y + 5.5, s["sub_lbl"], "mono", 9.8, TEXT_MUTED, anchor="end")

    # Footer hairline
    card.add(f'<line x1="28" y1="392" x2="{w - 28}" y2="392" stroke="{BORDER_CARD}" stroke-width="1"/>')
    foot_left = f"{len(slices)} core technologies · Flutter & Web" if use_custom else f"{len(slices)} languages · {fmt_bytes(total_bytes)} total"
    card.add_text(28, 414, foot_left, "mono", 10.8, TEXT_MUTED)
    card.add_text(w - 28, 414, f"top: {top_lang['name']}", "mono", 10.8, top_lang["col"], anchor="end")

    card.add_style(
        """
        .donut-slice{
          opacity:0.2;
          transform:translateY(-18px);
          animation:sliceDrop 0.58s cubic-bezier(.22,1,.36,1) forwards;
        }
        @keyframes sliceDrop{
          0%{opacity:0.2;transform:translateY(-18px);}
          100%{opacity:1;transform:translateY(0px);}
        }
        .donut-top-slice{
          animation:topSliceLift 5.6s ease-in-out infinite;
        }
        @keyframes topSliceLift{
          0%,26%{transform:translateY(0px);}
          46%,60%{transform:translateY(-13px);}
          80%,100%{transform:translateY(0px);}
        }
        """
    )
    card.add_reduced_style(".donut-slice,.donut-top-slice{opacity:1 !important;transform:none !important;}")
    return card.render()


# ---------------------------------------------------------------------------
# Card 5: Streak Card (Total contribs, Current streak + flame + progress ring, Longest streak)
# ---------------------------------------------------------------------------

def render_streak(cfg: Dict[str, Any], data: ProfileData, fonts: FontEngine) -> str:
    w, h = W_FULL, 236
    card = SvgCard(w, h, fonts, static=STATIC_MODE, title=f"{cfg['name']} — GitHub Contribution Streak")

    card.add_def(
        f"""
        <linearGradient id="streak-ring-grad" x1="0%" y1="0%" x2="100%" y2="100%">
          <stop offset="0%" stop-color="{ACCENT_TANGERINE}"/>
          <stop offset="55%" stop-color="{ACCENT_BUTTER}"/>
          <stop offset="100%" stop-color="{ACCENT_SAGE}"/>
        </linearGradient>
        <radialGradient id="flame-glow" cx="50%" cy="60%" r="55%">
          <stop offset="0%" stop-color="{ACCENT_TANGERINE}" stop-opacity="0.34"/>
          <stop offset="100%" stop-color="{ACCENT_TANGERINE}" stop-opacity="0"/>
        </radialGradient>
        """
    )

    if data.is_sample:
        add_sample_badge(card, w - 24, 28)

    # Vertical dividers separating the 3 balanced sections
    card.add(f'<line x1="426" y1="34" x2="426" y2="{h - 34}" stroke="{BORDER_CARD}" stroke-width="1"/>')
    card.add(f'<line x1="854" y1="34" x2="854" y2="{h - 34}" stroke="{BORDER_CARD}" stroke-width="1"/>')

    # Date ranges
    if data.calendar:
        d_first = fmt_date_short(parse_iso_date(data.calendar[0].date), with_year=True)
        d_last = fmt_date_short(parse_iso_date(data.calendar[-1].date), with_year=True)
        total_range = f"{d_first} – {d_last}"
    else:
        total_range = "Past 12 months"

    if data.current_streak > 0:
        cs0 = fmt_date_short(parse_iso_date(data.current_streak_range[0]), with_year=False)
        cs1 = fmt_date_short(parse_iso_date(data.current_streak_range[1]), with_year=True)
        cur_range = f"{cs0} – {cs1}" if data.current_streak > 1 else cs1
    else:
        cur_range = "No active streak today"

    if data.longest_streak > 0:
        ls0 = fmt_date_short(parse_iso_date(data.longest_streak_range[0]), with_year=False)
        ls1 = fmt_date_short(parse_iso_date(data.longest_streak_range[1]), with_year=True)
        long_range = f"{ls0} – {ls1}" if data.longest_streak > 1 else ls1
    else:
        long_range = "—"

    # --- Left Panel: Total Contributions ---
    lx = 213.0
    card.add_text(lx, 108, fmt_int(data.total_contributions), "b800", 52, TEXT_PRIMARY, anchor="middle")
    card.add_text(lx, 144, "TOTAL CONTRIBUTIONS", "mono", 12, ACCENT_TANGERINE, anchor="middle", letter_spacing=1.0)
    card.add_text(lx, 174, total_range, "b500", 13.5, TEXT_MUTED, anchor="middle")

    # --- Center Panel: Current Streak + Animated Progress Ring + Flickering Flame ---
    cx, cy = 640.0, 102.0
    r_ring = 56.0
    circ = 2.0 * math.pi * r_ring
    # Progress ratio: current / longest (or nice subtle arc if 0)
    denom = max(1, data.longest_streak)
    ratio = min(1.0, data.current_streak / denom) if data.current_streak > 0 else 0.06
    dash_target = circ * (1.0 - max(0.08, ratio))

    card.add(f'<circle cx="{fnum(cx)}" cy="{fnum(cy - 54)}" r="34" fill="url(#flame-glow)"/>')
    # Track circle
    card.add(
        f'<circle cx="{fnum(cx)}" cy="{fnum(cy)}" r="{fnum(r_ring)}" fill="none" '
        f'stroke="#1D2026" stroke-width="6.5"/>'
    )
    # Animated gradient progress arc (starts at top, rotated -90deg)
    card.add(
        f'<circle class="streak-arc" cx="{fnum(cx)}" cy="{fnum(cy)}" r="{fnum(r_ring)}" fill="none" '
        f'stroke="url(#streak-ring-grad)" stroke-width="6.5" stroke-linecap="round" '
        f'stroke-dasharray="{fnum(circ, 2)}" stroke-dashoffset="{fnum(dash_target, 2)}" '
        f'transform="rotate(-90 {fnum(cx)} {fnum(cy)})"/>'
    )
    # Dark notch badge at top of ring for crisp animated flame icon
    card.add(f'<circle cx="{fnum(cx)}" cy="{fnum(cy - r_ring)}" r="15.5" fill="{BG_CARD}"/>')
    # Layered flickering flame vector
    fx, fy = cx, cy - r_ring + 1.5
    card.add(
        f'<g class="flame-outer" style="transform-origin:{fnum(fx)}px {fnum(fy + 8)}px">'
        f'<path d="M {fnum(fx)} {fnum(fy - 14)} '
        f'C {fnum(fx + 6)} {fnum(fy - 7)} {fnum(fx + 11)} {fnum(fy - 1)} {fnum(fx + 9.5)} {fnum(fy + 6)} '
        f'C {fnum(fx + 8.5)} {fnum(fy + 11)} {fnum(fx + 4.5)} {fnum(fy + 13)} {fnum(fx)} {fnum(fy + 13)} '
        f'C {fnum(fx - 4.5)} {fnum(fy + 13)} {fnum(fx - 8.5)} {fnum(fy + 11)} {fnum(fx - 9.5)} {fnum(fy + 6)} '
        f'C {fnum(fx - 11)} {fnum(fy - 1)} {fnum(fx - 4.5)} {fnum(fy - 6)} {fnum(fx - 2.5)} {fnum(fy - 10)} '
        f'C {fnum(fx - 1.5)} {fnum(fy - 11.5)} {fnum(fx - 0.5)} {fnum(fy - 13)} {fnum(fx)} {fnum(fy - 14)} Z" '
        f'fill="{ACCENT_TANGERINE}"/>'
        f'<path class="flame-inner" style="transform-origin:{fnum(fx)}px {fnum(fy + 9)}px" '
        f'd="M {fnum(fx)} {fnum(fy - 5)} '
        f'C {fnum(fx + 3.5)} {fnum(fy - 0.5)} {fnum(fx + 5.5)} {fnum(fy + 3)} {fnum(fx + 4.8)} {fnum(fy + 7)} '
        f'C {fnum(fx + 4.2)} {fnum(fy + 10)} {fnum(fx + 2)} {fnum(fy + 11.5)} {fnum(fx)} {fnum(fy + 11.5)} '
        f'C {fnum(fx - 2)} {fnum(fy + 11.5)} {fnum(fx - 4.2)} {fnum(fy + 10)} {fnum(fx - 4.8)} {fnum(fy + 7)} '
        f'C {fnum(fx - 5.5)} {fnum(fy + 3)} {fnum(fx - 3.5)} {fnum(fy - 0.5)} {fnum(fx)} {fnum(fy - 5)} Z" '
        f'fill="{ACCENT_BUTTER}"/>'
        f'</g>'
    )

    card.add_text(cx, cy + 14, fmt_int(data.current_streak), "b800", 42, TEXT_PRIMARY, anchor="middle")
    card.add_text(cx, 184, "CURRENT STREAK", "mono", 12, ACCENT_BUTTER, anchor="middle", letter_spacing=1.0)
    card.add_text(cx, 208, cur_range, "b500", 13.5, TEXT_MUTED, anchor="middle")

    # --- Right Panel: Longest Streak ---
    rx = 1067.0
    card.add_text(rx, 108, fmt_int(data.longest_streak), "b800", 52, ACCENT_SAGE, anchor="middle")
    card.add_text(rx, 144, "LONGEST STREAK", "mono", 12, ACCENT_SAGE, anchor="middle", letter_spacing=1.0)
    card.add_text(rx, 174, long_range, "b500", 13.5, TEXT_MUTED, anchor="middle")

    card.add_style(
        f"""
        .streak-arc{{
          animation:ringDraw 1.5s cubic-bezier(.22,1,.36,1) both;
        }}
        @keyframes ringDraw{{
          from{{stroke-dashoffset:{fnum(circ, 2)};}}
          to{{stroke-dashoffset:{fnum(dash_target, 2)};}}
        }}
        .flame-outer{{animation:flameSway 1.7s ease-in-out infinite;}}
        .flame-inner{{animation:flameInner 1.2s ease-in-out infinite;}}
        @keyframes flameSway{{
          0%,100%{{transform:scale(1,1) rotate(-2deg);}}
          35%{{transform:scale(0.95,1.09) rotate(2.5deg);}}
          70%{{transform:scale(1.04,0.96) rotate(-1.5deg);}}
        }}
        @keyframes flameInner{{
          0%,100%{{transform:scale(1,1);opacity:0.96;}}
          50%{{transform:scale(0.88,1.14);opacity:1;}}
        }}
        """
    )
    card.add_reduced_style(
        f".streak-arc{{stroke-dashoffset:{fnum(dash_target, 2)} !important;}}\n"
        ".flame-outer,.flame-inner{transform:none !important;}"
    )
    return card.render()


# ---------------------------------------------------------------------------
# Card 6: "Contribution Tetris" (53x7 grid, gantry crane, bounce, clear, light mask, peak, today)
# ---------------------------------------------------------------------------

def render_contribution_tetris(cfg: Dict[str, Any], data: ProfileData, fonts: FontEngine) -> str:
    w, h = W_FULL, 368
    card = SvgCard(w, h, fonts, static=STATIC_MODE, title=f"{cfg['name']} — Contribution Tetris")

    # Header bar
    card.add_text(34, 42, "CONTRIBUTION TETRIS", "b800", 20, TEXT_PRIMARY, letter_spacing=0.4)
    card.add_text(
        292,
        41,
        f"53×7 grid · {fmt_int(data.total_contributions)} contributions in the last year",
        "mono",
        12,
        TEXT_MUTED,
    )

    # Less-to-More heat legend + Today indicator cleanly in top-right header (zero collision with bottom tooltip!)
    leg_end_x = w - 34.0
    more_w = fonts.measure("More", "mono", 11)
    less_w = fonts.measure("Less", "mono", 11)
    sw_size = 13.0
    sw_gap = 4.5
    sw_total = 6 * sw_size + 5 * sw_gap
    leg_x0 = leg_end_x - more_w - 8 - sw_total - 8 - less_w

    # Today legend neatly to the left of Less..More in the header
    today_hdr_w = fonts.measure("Today", "mono", 11) + 22
    th_x = leg_x0 - 22 - today_hdr_w
    card.add(
        f'<rect x="{fnum(th_x)}" y="31" width="11" height="11" rx="3" fill="none" '
        f'stroke="{ACCENT_TANGERINE}" stroke-width="1.8"/>'
    )
    card.add_text(th_x + 17, 41, "Today", "mono", 11, TEXT_MUTED)
    card.add(f'<line x1="{fnum(leg_x0 - 11)}" y1="29" x2="{fnum(leg_x0 - 11)}" y2="44" stroke="{BORDER_CARD}" stroke-width="1"/>')

    card.add_text(leg_x0, 41, "Less", "mono", 11, TEXT_MUTED)
    sq_start = leg_x0 + less_w + 8
    for li, col in enumerate(HEAT_SCALE):
        card.add(
            f'<rect x="{fnum(sq_start + li * (sw_size + sw_gap))}" y="30" width="{fnum(sw_size)}" '
            f'height="{fnum(sw_size)}" rx="3" fill="{col}" stroke="#2A2D34" stroke-width="0.6"/>'
        )
    card.add_text(sq_start + sw_total + 8, 41, "More", "mono", 11, TEXT_MUTED)

    # Build 53 columns × 7 rows (Sunday=0 .. Saturday=6) from real calendar
    days_sorted = sorted(data.calendar, key=lambda d: d.date)
    if not days_sorted:
        today = dt.date.today()
        days_sorted = [
            ContributionDay((today - dt.timedelta(days=i)).isoformat(), 0, 0)
            for i in range(370, -1, -1)
        ]

    # Group into calendar weeks (Sunday start)
    weeks: List[List[Optional[ContributionDay]]] = []
    cur_week: List[Optional[ContributionDay]] = [None] * 7
    for d in days_sorted:
        wd = (parse_iso_date(d.date).weekday() + 1) % 7  # Sun=0..Sat=6
        if wd == 0 and any(x is not None for x in cur_week):
            weeks.append(cur_week)
            cur_week = [None] * 7
        cur_week[wd] = d
    if any(x is not None for x in cur_week):
        weeks.append(cur_week)

    # Ensure exactly 53 columns
    if len(weeks) > 53:
        weeks = weeks[-53:]
    while len(weeks) < 53:
        weeks.insert(0, [None] * 7)

    # Grid geometry
    cell = 16.5
    gap = 4.2
    pitch = cell + gap  # 20.7px -> 53*20.7 - 4.2 = 1092.9px
    x0 = 120.0
    y0 = 148.0
    grid_w = 53 * pitch - gap
    grid_h = 7 * pitch - gap
    rail_y = 84.0

    # Find busiest day & today cell
    busiest = (0, 0, None)  # (col, row, day)
    today_pos = (52, 6, None)
    for ci, wk in enumerate(weeks):
        for ri, d in enumerate(wk):
            if d is None:
                continue
            today_pos = (ci, ri, d)
            if busiest[2] is None or d.count > busiest[2].count:
                busiest = (ci, ri, d)

    # --- Overhead Gantry Crane Rail ---
    card.add(
        f'<rect x="{fnum(x0 - 18)}" y="{fnum(rail_y)}" width="{fnum(grid_w + 36)}" height="7" rx="3.5" '
        f'fill="#23262E" stroke="#363A45" stroke-width="1"/>'
    )
    # Rail end stanchions
    card.add(f'<rect x="{fnum(x0 - 20)}" y="{fnum(rail_y - 5)}" width="8" height="17" rx="2" fill="#323640"/>')
    card.add(f'<rect x="{fnum(x0 + grid_w + 12)}" y="{fnum(rail_y - 5)}" width="8" height="17" rx="2" fill="#323640"/>')

    # --- Month labels cleanly aligned above grid (avoiding overlaps) ---
    last_month = ""
    last_label_x = -999.0
    for ci, wk in enumerate(weeks):
        first_day = next((d for d in wk if d is not None), None)
        if not first_day:
            continue
        m_str = parse_iso_date(first_day.date).strftime("%b")
        mx = x0 + ci * pitch
        if m_str != last_month and (mx - last_label_x) >= 44.0:
            card.add_text(mx, y0 - 12, m_str, "mono", 10.5, TEXT_MUTED)
            last_month = m_str
            last_label_x = mx

    # Weekday labels on the left
    for row_i, lbl in ((1, "Mon"), (3, "Wed"), (5, "Fri")):
        card.add_text(x0 - 14, y0 + row_i * pitch + 12, lbl, "mono", 10.5, TEXT_MUTED, anchor="end")

    # --- Light sweep mask matching all 53x7 cells ---
    mask_rects = []
    for ci, wk in enumerate(weeks):
        for ri, d in enumerate(wk):
            if d is None:
                continue
            cx_cell = x0 + ci * pitch
            cy_cell = y0 + ri * pitch
            mask_rects.append(
                f'<rect x="{fnum(cx_cell, 1)}" y="{fnum(cy_cell, 1)}" width="{fnum(cell)}" height="{fnum(cell)}" rx="3.2" fill="#FFFFFF"/>'
            )
    card.add_def(
        '<mask id="tetris-mask">' + "".join(mask_rects) + "</mask>\n"
        '<linearGradient id="tetris-sweep-grad" x1="0%" y1="0%" x2="100%" y2="0%">'
        '<stop offset="0%" stop-color="#FFF5D6" stop-opacity="0"/>'
        '<stop offset="48%" stop-color="#FFF5D6" stop-opacity="0.48"/>'
        '<stop offset="56%" stop-color="#FFFFFF" stop-opacity="0.72"/>'
        '<stop offset="100%" stop-color="#FFF5D6" stop-opacity="0"/>'
        '</linearGradient>'
    )

    # --- 53x7 Grid Cells (16s Tetris Drop + Bounce + Hold + Swell-Clear Loop) ---
    loop_s = 16.0
    drop_span_pct = 55.0  # crane drops cols 0..52 across 0%..55%
    clear_start_pct = 79.0
    clear_peak_pct = 84.5
    clear_end_pct = 90.0

    css_parts = []
    rm_parts = []

    cells_svg = ['<g id="tetris-grid">']
    for ci, wk in enumerate(weeks):
        p_arr = (ci / 52.0) * drop_span_pct  # exact % when crane arrives above column ci
        p_land = p_arr + 2.4
        p_b1 = p_arr + 3.2
        p_b2 = p_arr + 4.0

        if not STATIC_MODE:
            css_parts.append(
                f"@keyframes tc{ci}{{"
                f"0%,{fnum(p_arr, 2)}%{{opacity:0;transform:translateY(-48px) scale(0.88);}}"
                f"{fnum(p_land, 2)}%{{opacity:1;transform:translateY(3.5px) scale(1.02);}}"
                f"{fnum(p_b1, 2)}%{{opacity:1;transform:translateY(-2px) scale(0.99);}}"
                f"{fnum(p_b2, 2)}%,{fnum(clear_start_pct, 2)}%{{opacity:1;transform:translateY(0px) scale(1);}}"
                f"{fnum(clear_peak_pct, 2)}%{{opacity:0.95;transform:translateY(0px) scale(1.22);}}"
                f"{fnum(clear_end_pct, 2)}%,100%{{opacity:0;transform:translateY(0px) scale(0.2);}}}}"
                f".tcol-{ci}{{animation:tc{ci} {fnum(loop_s)}s ease-out infinite;}}"
            )
            rm_parts.append(f".tcol-{ci}{{opacity:1 !important;transform:none !important;}}")

        cells_svg.append(f'<g class="tcol-{ci}" style="transform-box:fill-box;transform-origin:center">')
        for ri, d in enumerate(wk):
            if d is None:
                continue
            cx_cell = x0 + ci * pitch
            cy_cell = y0 + ri * pitch
            col = HEAT_SCALE[d.level]
            stroke_c = "#2B2F37" if d.level == 0 else lighten_hex(col, 0.16)
            cells_svg.append(
                f'<rect x="{fnum(cx_cell, 1)}" y="{fnum(cy_cell, 1)}" width="{fnum(cell)}" height="{fnum(cell)}" '
                f'rx="3.2" fill="{col}" stroke="{stroke_c}" stroke-width="0.65"/>'
            )
        cells_svg.append("</g>")
    cells_svg.append("</g>")
    card.add("\n".join(cells_svg))

    # Diagonal light sweep passing cleanly through the grid squares via mask
    if not STATIC_MODE:
        card.add(
            f'<g mask="url(#tetris-mask)">'
            f'<rect class="tetris-sweep" x="{fnum(x0 - 160)}" y="{fnum(y0 - 20)}" width="130" height="{fnum(grid_h + 40)}" '
            f'fill="url(#tetris-sweep-grad)" transform="skewX(-18)"/>'
            f'</g>'
        )
        css_parts.append(
            f"@keyframes tSweep{{0%,58%{{transform:translateX(0px) skewX(-18deg);opacity:0;}}"
            f"62%{{opacity:0.95;}}"
            f"75%{{transform:translateX({fnum(grid_w + 320, 1)}px) skewX(-18deg);opacity:0.95;}}"
            f"78%,100%{{transform:translateX({fnum(grid_w + 340, 1)}px) skewX(-18deg);opacity:0;}}}}"
            f".tetris-sweep{{animation:tSweep {fnum(loop_s)}s ease-in-out infinite;}}"
        )
        rm_parts.append(".tetris-sweep{display:none !important;}")

    # --- Today pulsing ring ---
    t_ci, t_ri, _ = today_pos
    tx_c = x0 + t_ci * pitch
    ty_c = y0 + t_ri * pitch
    card.add(
        f'<rect class="today-pulse" x="{fnum(tx_c - 2.5)}" y="{fnum(ty_c - 2.5)}" '
        f'width="{fnum(cell + 5)}" height="{fnum(cell + 5)}" rx="5" fill="none" '
        f'stroke="{ACCENT_TANGERINE}" stroke-width="2"/>'
    )
    css_parts.append(
        ".today-pulse{transform-box:fill-box;transform-origin:center;animation:todayPulse 2s ease-in-out infinite;}\n"
        "@keyframes todayPulse{0%,100%{opacity:1;transform:scale(1);}50%{opacity:0.32;transform:scale(1.16);}}"
    )
    rm_parts.append(".today-pulse{opacity:1 !important;transform:none !important;}")

    # --- Gantry Crane (yellow trolley + cable + claw holding a block, synchronized on 16s loop) ---
    crane_x_start = x0 + cell / 2.0
    crane_travel = 52 * pitch
    crane_svg = (
        f'<g class="gantry-crane">'
        # Yellow trolley riding the rail
        f'<rect x="{fnum(crane_x_start - 16)}" y="{fnum(rail_y - 10)}" width="32" height="16" rx="4" '
        f'fill="{ACCENT_BUTTER}" stroke="#7A5B0B" stroke-width="1"/>'
        f'<rect x="{fnum(crane_x_start - 10)}" y="{fnum(rail_y - 7)}" width="20" height="4" rx="1.5" fill="#23262E"/>'
        # Rollers
        f'<circle cx="{fnum(crane_x_start - 10)}" cy="{fnum(rail_y + 7)}" r="3" fill="#A29C94"/>'
        f'<circle cx="{fnum(crane_x_start + 10)}" cy="{fnum(rail_y + 7)}" r="3" fill="#A29C94"/>'
        # Cable + claw assembly (bobs gently while dropping)
        f'<g class="crane-claw">'
        f'<line x1="{fnum(crane_x_start)}" y1="{fnum(rail_y + 6)}" x2="{fnum(crane_x_start)}" y2="{fnum(rail_y + 24)}" '
        f'stroke="#D5CEBF" stroke-width="2"/>'
        f'<path d="M {fnum(crane_x_start - 9)} {fnum(rail_y + 32)} L {fnum(crane_x_start - 5)} {fnum(rail_y + 23)} '
        f'L {fnum(crane_x_start + 5)} {fnum(rail_y + 23)} L {fnum(crane_x_start + 9)} {fnum(rail_y + 32)}" '
        f'fill="none" stroke="{ACCENT_BUTTER}" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"/>'
        # Carried Tetris block
        f'<rect class="crane-block" x="{fnum(crane_x_start - 6)}" y="{fnum(rail_y + 26)}" width="12" height="12" rx="2.5" '
        f'fill="{ACCENT_TANGERINE}" stroke="#FFF1D6" stroke-width="0.7"/>'
        f'</g></g>'
    )
    if STATIC_MODE:
        # Park crane cleanly above the busiest column in STATIC mode!
        b_ci = busiest[0]
        card.add(f'<g transform="translate({fnum(b_ci * pitch, 1)},0)">{crane_svg}</g>')
    else:
        card.add(crane_svg)
        css_parts.append(
            f"@keyframes craneRide{{"
            f"0%{{transform:translateX(0px);}}"
            f"{fnum(drop_span_pct, 2)}%{{transform:translateX({fnum(crane_travel, 1)}px);}}"
            f"77%{{transform:translateX({fnum(crane_travel, 1)}px);}}"
            f"95%,100%{{transform:translateX(0px);}}}}"
            f".gantry-crane{{animation:craneRide {fnum(loop_s)}s linear infinite;}}"
            f"@keyframes clawBob{{0%,100%{{transform:translateY(0px);}}50%{{transform:translateY(5px);}}}}"
            f".crane-claw{{animation:clawBob 0.34s ease-in-out infinite;}}"
            f"@keyframes blockHold{{0%,55%{{opacity:1;}}57%,95%{{opacity:0;}}97%,100%{{opacity:1;}}}}"
            f".crane-block{{animation:blockHold {fnum(loop_s)}s linear infinite;}}"
        )
        rm_parts.append(
            f".gantry-crane{{transform:translateX({fnum(busiest[0] * pitch, 1)}px) !important;}}\n"
            ".crane-claw{transform:none !important;}\n"
            ".crane-block{opacity:1 !important;}"
        )

    # --- Busiest day tooltip anchored cleanly below the grid (zero overlap with crane or month labels!) ---
    b_ci, b_ri, b_day = busiest
    if b_day is not None:
        bx_cell = x0 + b_ci * pitch + cell / 2.0
        by_cell = y0 + b_ri * pitch + cell
        b_date_lbl = fmt_date_short(parse_iso_date(b_day.date), with_year=True)
        tip_txt = f"Busiest day: {b_day.count} contribs on {b_date_lbl}"
        tip_w = fonts.measure(tip_txt, "mono", 11.2) + 26.0
        tip_x = max(x0, min(x0 + grid_w - tip_w, bx_cell - tip_w / 2.0))
        tip_y = 316.0

        # Subtle guide line from busiest cell down to tooltip pill
        card.add(
            f'<line x1="{fnum(bx_cell)}" y1="{fnum(by_cell + 2)}" x2="{fnum(bx_cell)}" y2="{fnum(tip_y)}" '
            f'stroke="{ACCENT_TANGERINE}" stroke-width="1.2" stroke-dasharray="2.5 2.5"/>'
        )
        card.add(
            f'<rect x="{fnum(x0 + b_ci * pitch - 1.5)}" y="{fnum(y0 + b_ri * pitch - 1.5)}" '
            f'width="{fnum(cell + 3)}" height="{fnum(cell + 3)}" rx="4" fill="none" '
            f'stroke="{ACCENT_BUTTER}" stroke-width="1.6"/>'
        )
        card.add(
            f'<rect x="{fnum(tip_x)}" y="{fnum(tip_y)}" width="{fnum(tip_w)}" height="28" rx="14" '
            f'fill="#1D1712" stroke="{ACCENT_TANGERINE}" stroke-width="1"/>'
        )
        card.add_text(tip_x + tip_w / 2.0, tip_y + 18, tip_txt, "mono", 11.2, ACCENT_BUTTER, anchor="middle")

    card.add_style("\n".join(css_parts))
    card.add_reduced_style("\n".join(rm_parts))
    return card.render()


# ---------------------------------------------------------------------------
# Card 7: Contribution Activity (Last 60 days 3D extruded ribbon + animateMotion ridge dot + peak tag)
# ---------------------------------------------------------------------------

def render_contribution_activity(cfg: Dict[str, Any], data: ProfileData, fonts: FontEngine) -> str:
    w, h = W_FULL, 366
    card = SvgCard(w, h, fonts, static=STATIC_MODE, title=f"{cfg['name']} — 60-Day Contribution Activity")

    days60 = sorted(data.calendar, key=lambda d: d.date)[-60:]
    if len(days60) < 2:
        today = dt.date.today()
        days60 = [
            ContributionDay((today - dt.timedelta(days=59 - i)).isoformat(), 0, 0)
            for i in range(60)
        ]

    total60 = sum(d.count for d in days60)
    max_val = max(d.count for d in days60)
    scale_max = max(max_val, 4)

    card.add_text(34, 42, "CONTRIBUTION ACTIVITY", "b800", 20, TEXT_PRIMARY, letter_spacing=0.4)
    card.add_text(
        318,
        41,
        f"last {len(days60)} days · 3D extruded terrain · {fmt_int(total60)} total",
        "mono",
        12,
        TEXT_MUTED,
    )
    if data.is_sample:
        add_sample_badge(card, w - 34, 40)

    # Chart geometry
    x_left = 80.0
    x_right = 1178.0
    y_base = 304.0
    chart_h = 172.0
    dx_iso = 38.0
    dy_iso = -24.0

    card.add_def(
        f"""
        <linearGradient id="ribbon-front" x1="0%" y1="0%" x2="0%" y2="100%">
          <stop offset="0%" stop-color="{ACCENT_TANGERINE}" stop-opacity="0.92"/>
          <stop offset="55%" stop-color="#9A4516" stop-opacity="0.72"/>
          <stop offset="100%" stop-color="#17191F" stop-opacity="0.95"/>
        </linearGradient>
        <radialGradient id="rider-glow" cx="50%" cy="50%" r="50%">
          <stop offset="0%" stop-color="#FFF7DC" stop-opacity="1"/>
          <stop offset="45%" stop-color="{ACCENT_BUTTER}" stop-opacity="0.85"/>
          <stop offset="100%" stop-color="{ACCENT_TANGERINE}" stop-opacity="0"/>
        </radialGradient>
        """
    )

    # Isometric floor plane + depth gridlines
    card.add(
        f'<polygon points="{fnum(x_left)},{fnum(y_base)} {fnum(x_left + dx_iso)},{fnum(y_base + dy_iso)} '
        f'{fnum(x_right + dx_iso)},{fnum(y_base + dy_iso)} {fnum(x_right)},{fnum(y_base)}" '
        f'fill="#14161B" stroke="{BORDER_CARD}" stroke-width="1"/>'
    )
    # Horizontal elevation reference lines (back wall)
    for frac in (0.25, 0.5, 0.75, 1.0):
        gy = y_base - frac * chart_h
        val_tick = int(round(scale_max * frac))
        card.add(
            f'<line x1="{fnum(x_left + dx_iso)}" y1="{fnum(gy + dy_iso)}" '
            f'x2="{fnum(x_right + dx_iso)}" y2="{fnum(gy + dy_iso)}" '
            f'stroke="{BORDER_CARD}" stroke-width="0.9" stroke-dasharray="3 5" opacity="0.75"/>'
        )
        card.add_text(x_left - 12, gy + 4, str(val_tick), "mono", 10.5, TEXT_MUTED, anchor="end")
    card.add_text(x_left - 12, y_base + 4, "0", "mono", 10.5, TEXT_MUTED, anchor="end")

    # Compute front ridge vertices
    n = len(days60)
    step_x = (x_right - x_left) / (n - 1)
    pts: List[Tuple[float, float, int, str]] = []
    for i, d in enumerate(days60):
        px = x_left + i * step_x
        py = y_base - (d.count / scale_max) * chart_h
        pts.append((px, py, d.count, d.date))

    # Isometric floor vertical grid ticks + date labels (6 evenly spaced dates)
    tick_indices = [0, 12, 24, 36, 48, n - 1]
    for ti in tick_indices:
        px, _, _, dstr = pts[ti]
        card.add(
            f'<line x1="{fnum(px)}" y1="{fnum(y_base)}" x2="{fnum(px + dx_iso)}" y2="{fnum(y_base + dy_iso)}" '
            f'stroke="{BORDER_CARD}" stroke-width="0.85" opacity="0.8"/>'
        )
        card.add_text(px, y_base + 22, fmt_date_short(parse_iso_date(dstr)), "mono", 10.5, TEXT_MUTED, anchor="middle")

    # Build 3D extruded ribbon group (rises smoothly from isometric floor!)
    ribbon_parts = [f'<g class="ribbon-rise" style="transform-origin:{fnum(x_left)}px {fnum(y_base)}px">']

    # 1) Back edge subtle silhouette line
    back_ridge_d = "M " + " L ".join(f"{fnum(px + dx_iso, 1)} {fnum(py + dy_iso, 1)}" for px, py, _, _ in pts)
    ribbon_parts.append(f'<path d="{back_ridge_d}" fill="none" stroke="#3B2B1C" stroke-width="1"/>')

    # 2) Roof quads shaded butter -> tangerine by elevation (sage-warm at floor valleys)
    for i in range(n - 1):
        x1, y1, c1, _ = pts[i]
        x2, y2, c2, _ = pts[i + 1]
        avg_h = ((c1 + c2) * 0.5) / scale_max
        if avg_h < 0.08:
            qcol = lerp_hex("#2C3E2D", ACCENT_SAGE, avg_h / 0.08)
        elif avg_h < 0.5:
            qcol = lerp_hex(ACCENT_SAGE, ACCENT_BUTTER, (avg_h - 0.08) / 0.42)
        else:
            qcol = lerp_hex(ACCENT_BUTTER, ACCENT_TANGERINE, (avg_h - 0.5) / 0.5)

        quad = (
            f"{fnum(x1, 1)},{fnum(y1, 1)} "
            f"{fnum(x2, 1)},{fnum(y2, 1)} "
            f"{fnum(x2 + dx_iso, 1)},{fnum(y2 + dy_iso, 1)} "
            f"{fnum(x1 + dx_iso, 1)},{fnum(y1 + dy_iso, 1)}"
        )
        ribbon_parts.append(
            f'<polygon points="{quad}" fill="{qcol}" stroke="{qcol}" stroke-width="0.45"/>'
        )

    # 3) Right end-cap vertical face
    rx_end, ry_end, _, _ = pts[-1]
    end_cap = (
        f"{fnum(rx_end, 1)},{fnum(ry_end, 1)} "
        f"{fnum(rx_end + dx_iso, 1)},{fnum(ry_end + dy_iso, 1)} "
        f"{fnum(rx_end + dx_iso, 1)},{fnum(y_base + dy_iso, 1)} "
        f"{fnum(rx_end, 1)},{fnum(y_base, 1)}"
    )
    ribbon_parts.append(f'<polygon points="{end_cap}" fill="#4A2310" opacity="0.88"/>')

    # 4) Gradient front face
    front_poly = (
        f"M {fnum(x_left, 1)} {fnum(y_base, 1)} "
        + " ".join(f"L {fnum(px, 1)} {fnum(py, 1)}" for px, py, _, _ in pts)
        + f" L {fnum(x_right, 1)} {fnum(y_base, 1)} Z"
    )
    ribbon_parts.append(f'<path d="{front_poly}" fill="url(#ribbon-front)"/>')

    # 5) Illuminated ridge line along front crest
    ridge_path = "M " + " L ".join(f"{fnum(px, 1)} {fnum(py, 1)}" for px, py, _, _ in pts)
    ribbon_parts.append(f'<path d="{ridge_path}" fill="none" stroke="#FFF1D0" stroke-width="2" stroke-linejoin="round"/>')

    # 6) Glowing dot riding the ridge via SMIL animateMotion
    peak_idx = max(range(n), key=lambda i: pts[i][2])
    pk_x, pk_y, pk_c, pk_date = pts[peak_idx]

    if STATIC_MODE:
        ribbon_parts.append(f'<circle cx="{fnum(pk_x, 1)}" cy="{fnum(pk_y, 1)}" r="12" fill="url(#rider-glow)"/>')
        ribbon_parts.append(f'<circle cx="{fnum(pk_x, 1)}" cy="{fnum(pk_y, 1)}" r="4.8" fill="#FFFFFF" stroke="{ACCENT_TANGERINE}" stroke-width="2"/>')
    else:
        ribbon_parts.append(
            f'<g class="ridge-rider">'
            f'<circle cx="0" cy="0" r="14" fill="url(#rider-glow)"/>'
            f'<circle cx="0" cy="0" r="4.8" fill="#FFFFFF" stroke="{ACCENT_TANGERINE}" stroke-width="2"/>'
            f'<animateMotion dur="7.5s" repeatCount="indefinite" path="{ridge_path}"/>'
            f'</g>'
        )

    ribbon_parts.append("</g>")
    card.add("\n".join(ribbon_parts))

    # --- Peak tag cleanly floating above the peak day (clamped horizontally) ---
    peak_lbl = f"Peak: {pk_c} · {fmt_date_short(parse_iso_date(pk_date))}"
    pw = fonts.measure(peak_lbl, "mono", 11.2) + 22.0
    px_box = max(x_left, min(x_right - pw, pk_x - pw / 2.0))
    py_box = max(58.0, pk_y - 54.0)

    card.add(
        f'<line x1="{fnum(pk_x)}" y1="{fnum(py_box + 26)}" x2="{fnum(pk_x)}" y2="{fnum(pk_y - 4)}" '
        f'stroke="{ACCENT_BUTTER}" stroke-width="1.2" stroke-dasharray="2.5 2.5"/>'
    )
    card.add(
        f'<rect x="{fnum(px_box)}" y="{fnum(py_box)}" width="{fnum(pw)}" height="26" rx="13" '
        f'fill="#1E1812" stroke="{ACCENT_BUTTER}" stroke-width="1.1"/>'
    )
    card.add_text(px_box + pw / 2.0, py_box + 17, peak_lbl, "mono", 11.2, ACCENT_BUTTER, anchor="middle")

    card.add_style(
        """
        .ribbon-rise{
          animation:ribbonGrow 1.3s cubic-bezier(.22,1,.36,1) both;
        }
        @keyframes ribbonGrow{
          0%{transform:scaleY(0.02);opacity:0.35;}
          100%{transform:scaleY(1);opacity:1;}
        }
        """
    )
    card.add_reduced_style(".ribbon-rise{transform:scaleY(1) !important;opacity:1 !important;}")
    return card.render()


# ---------------------------------------------------------------------------
# Card 8: Trophy Cabinet (7 auto-ranked 3D metal trophies on pedestals under spotlights)
# ---------------------------------------------------------------------------

def _rank_trophy(value: float, silver_at: float, gold_at: float) -> Tuple[str, str, float, str]:
    """Return (tier_name, engraved_code, progress_0_to_1, next_goal_label)."""
    if value >= gold_at:
        return "GOLD", "G", 1.0, "MAX TIER"
    if value >= silver_at:
        prog = (value - silver_at) / max(1e-6, gold_at - silver_at)
        return "SILVER", "S", max(0.08, min(1.0, prog)), f"next: {gold_at:g}"
    prog = value / max(1e-6, silver_at)
    return "BRONZE", "B", max(0.0, min(1.0, prog)), f"next: {silver_at:g}"


def render_trophies(cfg: Dict[str, Any], data: ProfileData, fonts: FontEngine) -> str:
    w, h = W_FULL, 362
    card = SvgCard(w, h, fonts, static=STATIC_MODE, title=f"{cfg['name']} — 3D Trophy Cabinet")

    card.add_text(34, 42, "TROPHY CABINET", "b800", 20, TEXT_PRIMARY, letter_spacing=0.4)
    card.add_text(230, 41, "7 auto-ranked 3D metal trophies · live milestone thresholds", "mono", 12, TEXT_MUTED)
    if data.is_sample:
        add_sample_badge(card, w - 34, 40)

    # Metallic turntable cylindrical gradients (Gold, Silver, Bronze)
    metal_palettes = {
        "GOLD":   ("#7D4E09", "#D89A22", "#FFF3BE", "#E6A92E", "#7D4E09"),
        "SILVER": ("#4F555E", "#A4ACB8", "#FFFFFF", "#B7BFC9", "#4F555E"),
        "BRONZE": ("#592B14", "#B86636", "#F7C59F", "#C4703F", "#592B14"),
    }
    tier_accent = {
        "GOLD": ACCENT_BUTTER,
        "SILVER": "#D6DCE6",
        "BRONZE": "#E39B6D",
    }

    for tier, (c0, c1, c2, c3, c4) in metal_palettes.items():
        gid = f"metal-{tier.lower()}"
        anim = ""
        if not STATIC_MODE:
            anim = (
                '<animate attributeName="x1" values="0;1" dur="4.2s" repeatCount="indefinite"/>'
                '<animate attributeName="x2" values="1;2" dur="4.2s" repeatCount="indefinite"/>'
            )
        card.add_def(
            f'<linearGradient id="{gid}" x1="0" y1="0" x2="1" y2="0" spreadMethod="repeat">'
            f'<stop offset="0%" stop-color="{c0}"/>'
            f'<stop offset="28%" stop-color="{c1}"/>'
            f'<stop offset="50%" stop-color="{c2}"/>'
            f'<stop offset="72%" stop-color="{c3}"/>'
            f'<stop offset="100%" stop-color="{c4}"/>'
            f'{anim}</linearGradient>'
        )
        # Overhead spotlight cone gradient
        acc = tier_accent[tier]
        card.add_def(
            f'<linearGradient id="spot-{tier.lower()}" x1="0%" y1="0%" x2="0%" y2="100%">'
            f'<stop offset="0%" stop-color="{acc}" stop-opacity="0.22"/>'
            f'<stop offset="70%" stop-color="{acc}" stop-opacity="0.06"/>'
            f'<stop offset="100%" stop-color="{acc}" stop-opacity="0"/>'
            f'</linearGradient>'
        )

    first_lbl = "Commits" if data.commits is not None else "Contribs"
    first_val = data.commits if data.commits is not None else data.total_contributions

    specs = [
        (first_lbl, float(first_val), fmt_int(first_val), 200.0, 500.0),
        ("Stars", float(data.stars), fmt_int(data.stars), 10.0, 50.0),
        ("PRs", float(data.prs), fmt_int(data.prs), 10.0, 50.0),
        ("Repos", float(data.repos), fmt_int(data.repos), 5.0, 15.0),
        ("Followers", float(data.followers), fmt_int(data.followers), 10.0, 50.0),
        ("Issues", float(data.issues), fmt_int(data.issues), 10.0, 50.0),
        ("Years", float(data.account_years), f"{data.account_years:.1f}y", 1.0, 3.0),
    ]

    pad_x = 34.0
    slot_w = (w - pad_x * 2) / 7.0  # ~173px each

    for idx, (label, num_val, disp_val, silv_th, gold_th) in enumerate(specs):
        tier, code, prog, next_lbl = _rank_trophy(num_val, silv_th, gold_th)
        gid = f"metal-{tier.lower()}"
        spot_id = f"spot-{tier.lower()}"
        acc = tier_accent[tier]
        cx = pad_x + slot_w * (idx + 0.5)

        # Subtle bay container
        bx = pad_x + idx * slot_w + 5
        bw = slot_w - 10
        card.add(
            f'<rect x="{fnum(bx)}" y="66" width="{fnum(bw)}" height="272" rx="14" '
            f'fill="{BG_SURFACE}" stroke="{BORDER_CARD}" stroke-width="1"/>'
        )

        # Spotlight lamp bar + descending light cone
        card.add(f'<rect x="{fnum(cx - 18)}" y="66" width="36" height="3" rx="1.5" fill="{acc}" opacity="0.85"/>')
        card.add(
            f'<polygon points="{fnum(cx - 18)},69 {fnum(cx + 18)},69 {fnum(cx + 58)},224 {fnum(cx - 58)},224" '
            f'fill="url(#{spot_id})"/>'
        )

        # Isometric 3D Pedestal beneath floating trophy
        py = 216.0
        pw = 46.0
        ph_iso = 13.0
        ped_h = 22.0
        card.add(
            # Left vertical face
            f'<polygon points="{fnum(cx - pw)},{fnum(py)} {fnum(cx)},{fnum(py + ph_iso)} '
            f'{fnum(cx)},{fnum(py + ph_iso + ped_h)} {fnum(cx - pw)},{fnum(py + ped_h)}" fill="#1D2027"/>'
            # Right vertical face
            f'<polygon points="{fnum(cx)},{fnum(py + ph_iso)} {fnum(cx + pw)},{fnum(py)} '
            f'{fnum(cx + pw)},{fnum(py + ped_h)} {fnum(cx)},{fnum(py + ph_iso + ped_h)}" fill="#121419"/>'
            # Top diamond deck
            f'<polygon points="{fnum(cx)},{fnum(py - ph_iso)} {fnum(cx + pw)},{fnum(py)} '
            f'{fnum(cx)},{fnum(py + ph_iso)} {fnum(cx - pw)},{fnum(py)}" '
            f'fill="#262A33" stroke="{acc}" stroke-opacity="0.42" stroke-width="1"/>'
            # Floating shadow ellipse on top of pedestal
            f'<ellipse cx="{fnum(cx)}" cy="{fnum(py)}" rx="24" ry="7" fill="#07080A" opacity="0.65"/>'
        )

        # Floating 3D Metal Trophy Cup
        ty = 114.0
        delay = idx * 0.35
        t_parts = [f'<g class="trophy-float" style="animation-delay:{fnum(delay)}s">']
        # Left & right graceful handles
        t_parts.append(
            f'<path d="M {fnum(cx - 21)} {fnum(ty + 8)} C {fnum(cx - 38)} {fnum(ty + 6)} '
            f'{fnum(cx - 37)} {fnum(ty + 34)} {fnum(cx - 17)} {fnum(ty + 37)}" '
            f'fill="none" stroke="url(#{gid})" stroke-width="4.5" stroke-linecap="round"/>'
        )
        t_parts.append(
            f'<path d="M {fnum(cx + 21)} {fnum(ty + 8)} C {fnum(cx + 38)} {fnum(ty + 6)} '
            f'{fnum(cx + 37)} {fnum(ty + 34)} {fnum(cx + 17)} {fnum(ty + 37)}" '
            f'fill="none" stroke="url(#{gid})" stroke-width="4.5" stroke-linecap="round"/>'
        )
        # Main chalice cup body
        t_parts.append(
            f'<path d="M {fnum(cx - 24)} {fnum(ty)} L {fnum(cx + 24)} {fnum(ty)} '
            f'C {fnum(cx + 23)} {fnum(ty + 34)} {fnum(cx + 14)} {fnum(ty + 52)} {fnum(cx)} {fnum(ty + 56)} '
            f'C {fnum(cx - 14)} {fnum(ty + 52)} {fnum(cx - 23)} {fnum(ty + 34)} {fnum(cx - 24)} {fnum(ty)} Z" '
            f'fill="url(#{gid})" stroke="#FFF6DF" stroke-opacity="0.32" stroke-width="0.8"/>'
        )
        # Top cup rim ellipse
        t_parts.append(
            f'<ellipse cx="{fnum(cx)}" cy="{fnum(ty)}" rx="24" ry="5.2" fill="{lighten_hex(acc, 0.25)}" '
            f'stroke="url(#{gid})" stroke-width="1.2"/>'
        )
        t_parts.append(
            f'<ellipse cx="{fnum(cx)}" cy="{fnum(ty)}" rx="19" ry="3.2" fill="#2A2013" opacity="0.58"/>'
        )
        # Stem + collar + circular base
        t_parts.append(
            f'<rect x="{fnum(cx - 5)}" y="{fnum(ty + 55)}" width="10" height="19" rx="2" fill="url(#{gid})"/>'
        )
        t_parts.append(
            f'<ellipse cx="{fnum(cx)}" cy="{fnum(ty + 64)}" rx="9.5" ry="3.2" fill="url(#{gid})"/>'
        )
        t_parts.append(
            f'<path d="M {fnum(cx - 19)} {fnum(ty + 80)} Q {fnum(cx - 15)} {fnum(ty + 72)} {fnum(cx)} {fnum(ty + 72)} '
            f'Q {fnum(cx + 15)} {fnum(ty + 72)} {fnum(cx + 19)} {fnum(ty + 80)} Z" fill="url(#{gid})"/>'
        )
        t_parts.append(
            f'<ellipse cx="{fnum(cx)}" cy="{fnum(ty + 80)}" rx="19" ry="4.2" fill="{darken_hex(acc, 0.55)}"/>'
        )
        # Engraved rank letter on cup
        t_parts.append(card.text_el(cx + 0.8, ty + 35.8, code, "b800", 24, "#FFFFFF", anchor="middle", opacity=0.42))
        t_parts.append(card.text_el(cx, ty + 35, code, "b800", 24, "#2B1904", anchor="middle"))
        t_parts.append("</g>")
        card.add("\n".join(t_parts))

        # Tier chip + metric name + value + progress bar below pedestal
        card.add_text(cx, 266, label.upper(), "mono", 10.5, TEXT_MUTED, anchor="middle", letter_spacing=0.8)
        card.add_text(cx, 290, disp_val, "b800", 21, TEXT_PRIMARY, anchor="middle")

        # Progress bar
        bar_w = bw - 30.0
        bar_x = cx - bar_w / 2.0
        bar_y = 304.0
        fill_w = bar_w * prog
        card.add(f'<rect x="{fnum(bar_x)}" y="{fnum(bar_y)}" width="{fnum(bar_w)}" height="6" rx="3" fill="#23262E"/>')
        if fill_w > 0.5:
            card.add(
                f'<rect x="{fnum(bar_x)}" y="{fnum(bar_y)}" width="{fnum(max(5.0, fill_w))}" height="6" rx="3" fill="{acc}"/>'
            )
        card.add_text(bar_x, 326, tier, "mono", 9.6, acc)
        card.add_text(bar_x + bar_w, 326, next_lbl, "mono", 9.6, TEXT_MUTED, anchor="end")

    card.add_style(
        """
        .trophy-float{animation:trophyBob 3.8s ease-in-out infinite;}
        @keyframes trophyBob{
          0%,100%{transform:translateY(0px);}
          50%{transform:translateY(-6.5px);}
        }
        """
    )
    card.add_reduced_style(".trophy-float{transform:none !important;}")
    return card.render()


# ---------------------------------------------------------------------------
# Card 9: GitHub Achievements (Hexagon badges with original drawn glyphs + x2/x3 tier chips)
# ---------------------------------------------------------------------------

def _hex_points(cx: float, cy: float, r: float) -> str:
    pts = []
    for k in range(6):
        ang = math.radians(60 * k - 90)
        pts.append(f"{fnum(cx + math.cos(ang) * r, 1)},{fnum(cy + math.sin(ang) * r, 1)}")
    return " ".join(pts)


def _achievement_glyph(slug: str, color: str) -> str:
    """Original hand-drawn SVG vector glyph centered in [-26..26, -26..26]."""
    if slug == "pull-shark":
        # Stylized shark fin slicing through waves + git PR merge circles
        return (
            f'<path d="M -17 10 Q -8 4 0 10 T 17 10" fill="none" stroke="{color}" stroke-width="2.2" stroke-linecap="round" opacity="0.65"/>'
            f'<path d="M -13 6 C -11 -7 -1 -18 11 -18 C 6 -9 7 0 13 6 Z" fill="{color}"/>'
            f'<circle cx="-11" cy="-12" r="3.4" fill="none" stroke="{ACCENT_BUTTER}" stroke-width="2"/>'
            f'<line x1="-11" y1="-8.5" x2="-11" y2="2" stroke="{ACCENT_BUTTER}" stroke-width="1.8" stroke-linecap="round"/>'
        )
    if slug == "yolo":
        # Bold soaring rocket / direct-push bolt
        return (
            f'<path d="M 14 -16 C 3 -15 -6 -8 -12 2 L -2 12 C 8 6 15 -3 16 -14 Z" fill="{color}"/>'
            f'<circle cx="4" cy="-4" r="3.5" fill="{BG_CARD}"/>'
            f'<path d="M -11 3 L -17 15 L -5 9" fill="{ACCENT_BUTTER}"/>'
            f'<path d="M -2 -10 L -12 -11 L -8 -4" fill="{ACCENT_TANGERINE}" opacity="0.85"/>'
            f'<path d="M 10 2 L 11 12 L 4 8" fill="{ACCENT_TANGERINE}" opacity="0.85"/>'
        )
    if slug == "quickdraw":
        # Crisp stopwatch + lightning flash bolt
        return (
            f'<circle cx="0" cy="3" r="15" fill="none" stroke="{color}" stroke-width="2.4"/>'
            f'<line x1="-5" y1="-16" x2="5" y2="-16" stroke="{color}" stroke-width="2.6" stroke-linecap="round"/>'
            f'<line x1="0" y1="-16" x2="0" y2="-12" stroke="{color}" stroke-width="2.4"/>'
            f'<path d="M 2 -6 L -6 4 L 0 4 L -2 13 L 7 2 L 1 2 Z" fill="{ACCENT_TANGERINE}"/>'
        )
    if slug == "starstruck":
        return (
            f'<path d="M 0 -18 L 5.2 -6.2 L 18 -4.8 L 8.4 3.8 L 11 16.5 L 0 10.2 L -11 16.5 L -8.4 3.8 L -18 -4.8 L -5.2 -6.2 Z" '
            f'fill="{color}"/>'
        )
    if slug == "pair-extraordinaire":
        return (
            f'<circle cx="-8" cy="-6" r="6" fill="{color}"/>'
            f'<circle cx="9" cy="-6" r="6" fill="{ACCENT_BUTTER}"/>'
            f'<path d="M -18 14 C -18 6 -13 3 -8 3 C -3 3 2 6 2 14" fill="{color}"/>'
            f'<path d="M -1 14 C -1 6 4 3 9 3 C 14 3 19 6 19 14" fill="{ACCENT_BUTTER}" opacity="0.9"/>'
        )
    if slug == "galaxy-brain":
        return (
            f'<circle cx="0" cy="0" r="14" fill="none" stroke="{color}" stroke-width="2.2"/>'
            f'<ellipse cx="0" cy="0" rx="18" ry="6.5" transform="rotate(-28)" fill="none" stroke="{ACCENT_BUTTER}" stroke-width="1.8"/>'
            f'<circle cx="0" cy="0" r="4.5" fill="{ACCENT_TANGERINE}"/>'
        )
    # Generic crest star fallback
    return (
        f'<polygon points="0,-16 4.5,-5 16,-4 7,4 9.8,15.5 0,9.5 -9.8,15.5 -7,4 -16,-4 -4.5,-5" fill="{color}"/>'
    )


def render_achievements(cfg: Dict[str, Any], data: ProfileData, fonts: FontEngine) -> str:
    w, h = W_FULL, 290
    card = SvgCard(w, h, fonts, static=STATIC_MODE, title=f"{cfg['name']} — GitHub Achievements")

    card.add_text(34, 42, "GITHUB ACHIEVEMENTS", "b800", 20, TEXT_PRIMARY, letter_spacing=0.4)
    card.add_text(
        290,
        41,
        f"scraped from github.com/{data.username}?tab=achievements · {len(data.achievements)} unlocked",
        "mono",
        12,
        TEXT_MUTED,
    )
    if data.is_sample:
        add_sample_badge(card, w - 34, 40)

    items = data.achievements
    if not items:
        card.add_text(w / 2, 168, "No public achievements detected yet.", "b500", 16, TEXT_MUTED, anchor="middle")
        return card.render()

    tier_colors = {
        "gold":   (ACCENT_BUTTER, "#8E5E0B", "#261E0E"),
        "silver": ("#DDE3EC", "#707885", "#1A1D23"),
        "bronze": ("#E39B6D", "#784020", "#221712"),
        "default": (ACCENT_TANGERINE, "#7E3C12", "#221711"),
    }

    # Define bezel gradients for each tier
    for tk, (hi, lo, _) in tier_colors.items():
        card.add_def(
            f'<linearGradient id="ach-rim-{tk}" x1="0%" y1="0%" x2="100%" y2="100%">'
            f'<stop offset="0%" stop-color="{hi}"/>'
            f'<stop offset="100%" stop-color="{lo}"/>'
            f'</linearGradient>'
        )

    n = len(items)
    max_span = min(w - 140.0, n * 245.0)
    step = max_span / max(1, n)
    start_x = (w - step * (n - 1)) / 2.0
    cy = 148.0

    css_parts = []
    rm_parts = []

    for idx, ach in enumerate(items):
        cx = start_x + idx * step
        # Give YOLO / Quickdraw distinct warm palette borders when tier is default
        if ach.tier == "default" and ach.slug == "quickdraw":
            accent, inner_bg, rim_id = ACCENT_BUTTER, "#221E12", "ach-rim-gold"
        elif ach.tier == "default" and ach.slug == "yolo":
            accent, inner_bg, rim_id = ACCENT_SAGE, "#142017", "ach-rim-default"
        else:
            accent, _, inner_bg = tier_colors.get(ach.tier, tier_colors["default"])
            rim_id = f"ach-rim-{ach.tier if ach.tier in tier_colors else 'default'}"

        # Subtle backing card bay
        bay_w = min(210.0, step - 20.0) if n > 1 else 240.0
        card.add(
            f'<rect x="{fnum(cx - bay_w / 2)}" y="68" width="{fnum(bay_w)}" height="198" rx="16" '
            f'fill="{BG_SURFACE}" stroke="{BORDER_CARD}" stroke-width="1"/>'
        )

        # Animated hexagon medallion (spins in + periodic 3D flip!)
        flip_delay = idx * 2.4
        hex_g = [
            f'<g class="ach-hex" style="transform-origin:{fnum(cx)}px {fnum(cy)}px;animation-delay:{fnum(flip_delay)}s">'
        ]
        # Soft drop shadow
        hex_g.append(f'<polygon points="{_hex_points(cx, cy + 6, 53)}" fill="#050608" opacity="0.6"/>')
        # Outer metallic beveled hexagon
        hex_g.append(
            f'<polygon points="{_hex_points(cx, cy, 52)}" fill="url(#{rim_id})" '
            f'stroke="{accent}" stroke-width="1.4" stroke-linejoin="round"/>'
        )
        # Inner recessed hexagon
        hex_g.append(
            f'<polygon points="{_hex_points(cx, cy, 44.5)}" fill="{inner_bg}" '
            f'stroke="#FFFFFF" stroke-opacity="0.14" stroke-width="1" stroke-linejoin="round"/>'
        )
        # Original drawn glyph centered inside hexagon
        hex_g.append(f'<g transform="translate({fnum(cx)},{fnum(cy)})">{_achievement_glyph(ach.slug, accent)}</g>')

        # x2 / x3 tier chip when multiplier > 1
        if ach.multiplier:
            chip_x = cx + 24.0
            chip_y = cy + 24.0
            chip_w = max(32.0, fonts.measure(ach.multiplier, "b800", 12) + 14.0)
            hex_g.append(
                f'<rect x="{fnum(chip_x - chip_w / 2)}" y="{fnum(chip_y - 11)}" width="{fnum(chip_w)}" height="22" '
                f'rx="11" fill="{accent}" stroke="{BG_CARD}" stroke-width="2"/>'
            )
            hex_g.append(card.text_el(chip_x, chip_y + 4, ach.multiplier, "b800", 12, TEXT_DARK, anchor="middle"))

        hex_g.append("</g>")
        card.add("\n".join(hex_g))

        # Title + criterion subtitle
        card.add_text(cx, 228, ach.name, "b700", 16, TEXT_PRIMARY, anchor="middle")
        card.add_text(cx, 248, ach.subtitle, "mono", 10.5, TEXT_MUTED, anchor="middle")

    css_parts.append(
        """
        .ach-hex{
          animation:achSpinFlip 9s cubic-bezier(.22,1,.36,1) infinite;
        }
        @keyframes achSpinFlip{
          0%{transform:scaleX(0.05) rotate(-18deg);opacity:0.4;}
          8%{transform:scaleX(1) rotate(0deg);opacity:1;}
          68%{transform:scaleX(1) rotate(0deg);opacity:1;}
          74%{transform:scaleX(0.06) rotate(4deg);opacity:0.9;}
          80%{transform:scaleX(1) rotate(0deg);opacity:1;}
          100%{transform:scaleX(1) rotate(0deg);opacity:1;}
        }
        """
    )
    rm_parts.append(".ach-hex{transform:none !important;opacity:1 !important;}")
    card.add_style("\n".join(css_parts))
    card.add_reduced_style("\n".join(rm_parts))
    return card.render()


# ---------------------------------------------------------------------------
# Card 10: Competitive Programming (4 solid-colour cards: Tangerine, Blush, Sage, Butter)
# ---------------------------------------------------------------------------

def render_competitive(cfg: Dict[str, Any], fonts: FontEngine, icons: Dict[str, Any]) -> str:
    w, h = W_FULL, 250
    # Transparent outer canvas holding 4 crisp solid-color 18px rounded cards!
    card = SvgCard(w, h, fonts, static=STATIC_MODE, draw_frame=False, title=f"{cfg['name']} — Competitive Programming")

    platforms = cfg["competitive_programming"][:4]
    gap = 20.0
    cw = (w - gap * 3) / 4.0  # 305.0px exact
    ch = 220.0
    cy0 = 16.0

    card.add_def(
        """
        <linearGradient id="cp-shine" x1="0%" y1="0%" x2="100%" y2="0%">
          <stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>
          <stop offset="48%" stop-color="#FFFFFF" stop-opacity="0.34"/>
          <stop offset="54%" stop-color="#FFFFFF" stop-opacity="0.46"/>
          <stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>
        </linearGradient>
        """
    )

    for idx, p in enumerate(platforms):
        px = idx * (cw + gap)
        bg = p["bg"]
        slug = p["icon"]
        started = bool(p.get("started", False))
        clip_id = f"cp-clip-{idx}"
        card.add_def(
            f'<clipPath id="{clip_id}"><rect x="{fnum(px)}" y="{fnum(cy0)}" width="{fnum(cw)}" height="{fnum(ch)}" rx="18"/></clipPath>'
        )

        float_delay = idx * 0.65
        shine_delay = idx * 1.4

        g_parts = [f'<g class="cp-float" style="animation-delay:{fnum(float_delay)}s">']
        # Card base + soft top highlight rim
        g_parts.append(
            f'<rect x="{fnum(px)}" y="{fnum(cy0)}" width="{fnum(cw)}" height="{fnum(ch)}" rx="18" '
            f'fill="{bg}" stroke="{darken_hex(bg, 0.72)}" stroke-width="1"/>'
        )
        g_parts.append(f'<g clip-path="url(#{clip_id})">')
        # Subtle warm surface sheen at top
        g_parts.append(
            f'<ellipse cx="{fnum(px + cw * 0.25)}" cy="{fnum(cy0 - 15)}" rx="160" ry="70" fill="#FFFFFF" opacity="0.16"/>'
        )
        # Big faded logo watermark in bottom-right
        g_parts.append(card.icon_group(icons, slug, px + cw - 116, cy0 + ch - 114, 128, fill=TEXT_DARK, opacity=0.11))

        # Diagonal shine sweep
        if not STATIC_MODE:
            g_parts.append(
                f'<rect class="cp-shine-bar" x="{fnum(px - 140)}" y="{fnum(cy0 - 20)}" width="92" height="{fnum(ch + 40)}" '
                f'fill="url(#cp-shine)" transform="skewX(-22)" style="animation-delay:{fnum(shine_delay)}s"/>'
            )

        # Top row: dark icon badge + platform title
        g_parts.append(
            f'<rect x="{fnum(px + 20)}" y="{fnum(cy0 + 20)}" width="36" height="36" rx="10" fill="#0F1012" fill-opacity="0.13"/>'
        )
        g_parts.append(card.icon_group(icons, slug, px + 28, cy0 + 28, 20, fill=TEXT_DARK))
        g_parts.append(card.text_el(px + 66, cy0 + 44, p["name"], "b800", 21, TEXT_DARK))

        # Status chip
        chip_txt = f"@{p['handle']}" if (started and p.get("handle")) else "NOT STARTED YET"
        chip_w = fonts.measure(chip_txt, "mono", 10, letter_spacing=0.6) + 18.0
        g_parts.append(
            f'<rect x="{fnum(px + 20)}" y="{fnum(cy0 + 68)}" width="{fnum(chip_w)}" height="22" rx="11" '
            f'fill="#0F1012" fill-opacity="0.12" stroke="#0F1012" stroke-opacity="0.24" stroke-width="1"/>'
        )
        g_parts.append(card.text_el(px + 20 + chip_w / 2, cy0 + 82.5, chip_txt, "mono", 10, TEXT_DARK, anchor="middle", letter_spacing=0.6))

        # Main metric / honest "Not Started Yet" body (never fabricate stats!)
        if started and p.get("solved") is not None:
            solved = int(p["solved"])
            goal = max(1, int(p.get("goal", 100)))
            pct = min(1.0, solved / goal)
            g_parts.append(card.text_el(px + 20, cy0 + 132, fmt_int(solved), "b800", 34, TEXT_DARK))
            g_parts.append(card.text_el(px + 20, cy0 + 152, p.get("metric_label", "Solved"), "b500", 12.5, TEXT_DARK_MUTED))
            prog_left = f"{int(round(pct * 100))}% of {goal} goal"
            prog_right = p.get("rank_label", "Active")
        else:
            pct = 0.0
            g_parts.append(card.text_el(px + 20, cy0 + 128, "Not Started Yet", "b800", 22, TEXT_DARK))
            g_parts.append(card.text_el(px + 20, cy0 + 149, "Ready for future profile data", "mono", 11, TEXT_DARK_MUTED))
            prog_left = "0% · awaiting launch"
            prog_right = "CONFIG READY"

        # Bottom progress bar
        bx = px + 20.0
        bw = cw - 40.0
        by = cy0 + ch - 42.0
        g_parts.append(f'<rect x="{fnum(bx)}" y="{fnum(by)}" width="{fnum(bw)}" height="7" rx="3.5" fill="#0F1012" fill-opacity="0.18"/>')
        if pct > 0.0:
            g_parts.append(
                f'<rect x="{fnum(bx)}" y="{fnum(by)}" width="{fnum(max(8.0, bw * pct))}" height="7" rx="3.5" fill="{TEXT_DARK}"/>'
            )
        g_parts.append(card.text_el(bx, by + 22, prog_left, "mono", 10.2, TEXT_DARK_MUTED))
        g_parts.append(card.text_el(bx + bw, by + 22, prog_right, "mono", 9.8, TEXT_DARK, anchor="end", opacity=0.72))

        g_parts.append("</g></g>")
        card.add("\n".join(g_parts))

    card.add_style(
        """
        .cp-float{animation:cpFloat 5.6s ease-in-out infinite;}
        @keyframes cpFloat{
          0%,100%{transform:translateY(0px);}
          50%{transform:translateY(-6px);}
        }
        .cp-shine-bar{animation:cpShine 7.2s ease-in-out infinite;opacity:0;}
        @keyframes cpShine{
          0%,56%{transform:translateX(0px) skewX(-22deg);opacity:0;}
          62%{opacity:1;}
          78%{transform:translateX(540px) skewX(-22deg);opacity:1;}
          82%,100%{transform:translateX(560px) skewX(-22deg);opacity:0;}
        }
        """
    )
    card.add_reduced_style(".cp-float{transform:none !important;}.cp-shine-bar{display:none !important;}")
    return card.render()


# ---------------------------------------------------------------------------
# Card 11: Five Project Cards (Solid warm colours, 630px half-card width, clickable in README)
# ---------------------------------------------------------------------------

def render_project_card(project: Dict[str, Any], idx: int, fonts: FontEngine, icons: Dict[str, Any]) -> str:
    w, h = W_HALF, 248
    bg = project["bg"]
    card = SvgCard(
        w,
        h,
        fonts,
        static=STATIC_MODE,
        frame_bg=bg,
        frame_border=darken_hex(bg, 0.72),
        radius=CARD_RADIUS,
        title=f"{project['name']} — Project Card",
    )

    clip_id = f"proj-clip-{idx}"
    card.add_def(
        f'<clipPath id="{clip_id}"><rect x="1" y="1" width="{w - 2}" height="{h - 2}" rx="{CARD_RADIUS - 1}"/></clipPath>\n'
        '<linearGradient id="proj-shine" x1="0%" y1="0%" x2="100%" y2="0%">'
        '<stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>'
        '<stop offset="50%" stop-color="#FFFFFF" stop-opacity="0.32"/>'
        '<stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>'
        '</linearGradient>'
    )

    card.add(f'<g clip-path="url(#{clip_id})">')
    # Subtle top warm gloss
    card.add(f'<ellipse cx="140" cy="-24" rx="260" ry="96" fill="#FFFFFF" opacity="0.16"/>')

    # Faded watermark icon in bottom-right
    wm_slug = project.get("watermark_icon", "globe")
    card.add(card.icon_group(icons, wm_slug, w - 134, h - 122, 138, fill=TEXT_DARK, opacity=0.095))

    # Diagonal shine sweep
    if not STATIC_MODE:
        card.add(
            f'<rect class="proj-shine-bar" x="-160" y="-20" width="110" height="{h + 40}" '
            f'fill="url(#proj-shine)" transform="skewX(-22)" style="animation-delay:{fnum(idx * 1.1)}s"/>'
        )

    # Top row: Project Name + Status Chip (right-aligned)
    status_txt = project.get("status", "LIVE")
    st_w = fonts.measure(status_txt, "mono", 10.8, letter_spacing=0.8) + 24.0
    st_x = w - 28.0 - st_w
    card.add(
        f'<rect x="{fnum(st_x)}" y="24" width="{fnum(st_w)}" height="26" rx="13" '
        f'fill="#0F1012" fill-opacity="0.14" stroke="#0F1012" stroke-opacity="0.3" stroke-width="1"/>'
    )
    card.add(f'<circle cx="{fnum(st_x + 11)}" cy="37" r="3.2" fill="{TEXT_DARK}"/>')
    card.add_text(st_x + 19, 41, status_txt, "mono", 10.8, TEXT_DARK, letter_spacing=0.8)

    max_title_w = st_x - 42.0
    title_str = fonts.truncate(project["name"], "b800", 26, max_title_w)
    card.add_text(28, 48, title_str, "b800", 26, TEXT_DARK, letter_spacing=-0.3)

    # Subtle divider line
    card.add(f'<line x1="28" y1="68" x2="{w - 28}" y2="68" stroke="#0F1012" stroke-opacity="0.14" stroke-width="1"/>')

    # Clean two-line description (strictly supplied info, exact hmtx wrapping)
    desc_lines = project.get("description_lines", [])
    if not desc_lines and project.get("description"):
        desc_lines = fonts.wrap(project["description"], "b500", 16, w - 72, max_lines=2)
    for li, ln in enumerate(desc_lines[:2]):
        tr = fonts.truncate(ln, "b500", 16, w - 68)
        card.add_text(28, 106 + li * 26, tr, "b500", 16, TEXT_DARK_MUTED if li == 1 else TEXT_DARK)

    # Bottom row (y = 186..220):
    # Left: Language Pill (if configured in config.json) OR honest category pill (never fabricated!)
    pill_y = 188.0
    lang_val = (project.get("language") or "").strip()
    pill_txt = lang_val if lang_val else project.get("category_pill", "Project")
    pill_w = fonts.measure(pill_txt, "b700", 12.5) + 34.0
    card.add(
        f'<rect x="28" y="{fnum(pill_y)}" width="{fnum(pill_w)}" height="32" rx="16" '
        f'fill="{TEXT_DARK}"/>'
    )
    card.add(f'<circle cx="42" cy="{fnum(pill_y + 16)}" r="4" fill="{bg}"/>')
    card.add_text(53, pill_y + 20.5, pill_txt, "b700", 12.5, TEXT_PRIMARY)

    # Right: Configurable tech-logo chips (populated when Siva adds tech_icons in config.json)
    # When empty, display clean live link domain pill with external-link vector arrow (zero invented tech!)
    tech_icons = project.get("tech_icons") or []
    if tech_icons:
        cur_rx = w - 28.0
        for slug in reversed(tech_icons[:5]):
            ic = icons.get(slug) or icons["globe"]
            lbl = ic["title"]
            cw_chip = fonts.measure(lbl, "mono", 10.5) + 34.0
            cx_chip = cur_rx - cw_chip
            if cx_chip < 28 + pill_w + 12:
                break
            card.add(
                f'<rect x="{fnum(cx_chip)}" y="{fnum(pill_y)}" width="{fnum(cw_chip)}" height="32" rx="16" '
                f'fill="#0F1012" fill-opacity="0.12" stroke="#0F1012" stroke-opacity="0.22" stroke-width="1"/>'
            )
            card.add(card.icon_group(icons, slug, cx_chip + 10, pill_y + 8.5, 15, fill=TEXT_DARK))
            card.add_text(cx_chip + 30, pill_y + 20, lbl, "mono", 10.5, TEXT_DARK)
            cur_rx = cx_chip - 8.0
    else:
        dom = project.get("domain_label", "Visit Project")
        dom_w = fonts.measure(dom, "mono", 11.5) + 64.0
        dom_x = w - 28.0 - dom_w
        card.add(
            f'<rect x="{fnum(dom_x)}" y="{fnum(pill_y)}" width="{fnum(dom_w)}" height="32" rx="16" '
            f'fill="#0F1012" fill-opacity="0.12" stroke="#0F1012" stroke-opacity="0.26" stroke-width="1"/>'
        )
        card.add(card.icon_group(icons, wm_slug, dom_x + 12, pill_y + 8.5, 15, fill=TEXT_DARK))
        card.add_text(dom_x + 33, pill_y + 20, dom, "mono", 11.5, TEXT_DARK)
        # Crisp external-link vector arrow with generous breathing room
        ax = dom_x + dom_w - 20.0
        ay = pill_y + 11.5
        card.add(
            f'<path d="M {fnum(ax)} {fnum(ay + 8.5)} L {fnum(ax + 8)} {fnum(ay + 0.5)} '
            f'M {fnum(ax + 2.5)} {fnum(ay + 0.5)} H {fnum(ax + 8)} V {fnum(ay + 6)}" '
            f'fill="none" stroke="{TEXT_DARK}" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round"/>'
        )

    card.add("</g>")

    card.add_style(
        """
        .proj-shine-bar{animation:projShine 7.6s ease-in-out infinite;opacity:0;}
        @keyframes projShine{
          0%,58%{transform:translateX(0px) skewX(-22deg);opacity:0;}
          64%{opacity:1;}
          80%{transform:translateX(840px) skewX(-22deg);opacity:1;}
          84%,100%{transform:translateX(860px) skewX(-22deg);opacity:0;}
        }
        """
    )
    card.add_reduced_style(".proj-shine-bar{display:none !important;}")
    return card.render()


# ---------------------------------------------------------------------------
# Card 12: Seven Link Buttons (176x74 each, real logos + glowing underline)
# ---------------------------------------------------------------------------

def render_link_button(link: Dict[str, Any], idx: int, fonts: FontEngine, icons: Dict[str, Any]) -> str:
    w, h = 176, 74
    active = bool((link.get("url") or "").strip())
    acc = link.get("accent", ACCENT_TANGERINE)
    label = link["label"]
    slug = link["icon"]

    card = SvgCard(
        w,
        h,
        fonts,
        static=STATIC_MODE,
        radius=14,
        frame_border=BORDER_SUBTLE if active else BORDER_CARD,
        title=f"{label} — {'Link' if active else 'Coming Soon'}",
    )

    card.add_def(
        f"""
        <filter id="glow-{idx}" x="-30%" y="-120%" width="160%" height="340%">
          <feGaussianBlur stdDeviation="3.2" result="blur"/>
          <feMerge><feMergeNode in="blur"/><feMergeNode in="SourceGraphic"/></feMerge>
        </filter>
        <linearGradient id="ul-{idx}" x1="0%" y1="0%" x2="100%" y2="0%">
          <stop offset="0%" stop-color="{acc}" stop-opacity="0.15"/>
          <stop offset="50%" stop-color="{acc}" stop-opacity="{1.0 if active else 0.45}"/>
          <stop offset="100%" stop-color="{acc}" stop-opacity="0.15"/>
        </linearGradient>
        """
    )

    # Center icon + label cleanly using exact hmtx measurement
    lbl_fs = 13.5 if len(label) <= 10 else 12.0
    lbl_w = fonts.measure(label, "b700", lbl_fs)
    ic_sz = 20.0
    gap = 9.0
    tot_w = ic_sz + gap + lbl_w
    x0 = (w - tot_w) / 2.0
    cy = 34.0 if active else 31.0

    ic_fill = acc if active else TEXT_MUTED
    txt_fill = TEXT_PRIMARY if active else TEXT_MUTED

    card.add(card.icon_group(icons, slug, x0, cy - ic_sz / 2.0, ic_sz, fill=ic_fill, opacity=1.0 if active else 0.72))
    card.add_text(x0 + ic_sz + gap, cy + 5.0, label, "b700", lbl_fs, txt_fill)

    if not active:
        card.add_text(w / 2.0, 52.0, "not added yet", "mono", 8.8, "#6E6A64", anchor="middle")

    # Glowing animated underline
    ul_w = 112.0 if active else 76.0
    ul_x = (w - ul_w) / 2.0
    ul_y = 60.0
    card.add(
        f'<rect class="btn-glow" x="{fnum(ul_x)}" y="{fnum(ul_y)}" width="{fnum(ul_w)}" height="3.2" rx="1.6" '
        f'fill="url(#ul-{idx})" filter="url(#glow-{idx})" style="animation-delay:{fnum(idx * 0.4)}s"/>'
    )

    card.add_style(
        """
        .btn-glow{animation:ulPulse 3.2s ease-in-out infinite;}
        @keyframes ulPulse{0%,100%{opacity:0.55;}50%{opacity:1;}}
        """
    )
    card.add_reduced_style(".btn-glow{opacity:0.9 !important;}")
    return card.render()


# ---------------------------------------------------------------------------
# Card 13: Monospace Typing Footer
# ---------------------------------------------------------------------------

def render_footer(cfg: Dict[str, Any], fonts: FontEngine) -> str:
    w, h = W_FULL, 76
    card = SvgCard(w, h, fonts, static=STATIC_MODE, title="Footer Message")

    prompt = "~/siva $ "
    msg = cfg.get("footer_text", "Thanks for stopping by — let's build something that scales.")
    fs = 16.5

    pw = fonts.measure(prompt, "mono", fs)
    mw = fonts.measure(msg, "mono", fs)
    total_w = pw + mw + 16.0
    x_start = (w - total_w) / 2.0
    x_msg = x_start + pw
    y_txt = 44.0

    # Prompt
    card.add_text(x_start, y_txt, prompt, "mono", fs, ACCENT_TANGERINE)

    if STATIC_MODE:
        card.add_text(x_msg, y_txt, msg, "mono", fs, TEXT_PRIMARY)
        card.add(
            f'<rect x="{fnum(x_msg + mw + 4)}" y="{fnum(y_txt - 14.5)}" width="10" height="18.5" rx="2" fill="{ACCENT_TANGERINE}"/>'
        )
    else:
        n_ch = len(msg)
        dur = 10.5
        card.add_def(
            f'<clipPath id="ft-clip"><rect class="ft-mask" x="{fnum(x_msg)}" y="18" width="0" height="38"/></clipPath>'
        )
        card.add(f'<g clip-path="url(#ft-clip)">{card.text_el(x_msg, y_txt, msg, "mono", fs, TEXT_PRIMARY)}</g>')
        card.add(
            f'<rect class="ft-cur" x="{fnum(x_msg + 2)}" y="{fnum(y_txt - 14.5)}" width="10" height="18.5" rx="2" fill="{ACCENT_TANGERINE}"/>'
        )

        # Exact hmtx-measured typing keyframes
        mask_kf = ["@keyframes ftMask{0%{width:0px;}"]
        cur_kf = ["@keyframes ftCur{0%{transform:translateX(0px);opacity:1;}"]
        p_type_end = 52.0
        p_hold_end = 86.0
        p_erase_end = 96.0

        for s in range(1, n_ch + 1):
            pct = (p_type_end * s) / n_ch
            px_w = fonts.measure(msg[:s], "mono", fs)
            mask_kf.append(f"{fnum(pct, 2)}%{{width:{fnum(px_w, 1)}px;}}")
            cur_kf.append(f"{fnum(pct, 2)}%{{transform:translateX({fnum(px_w + 3, 1)}px);opacity:1;}}")

        for b in range(1, 7):
            bp = p_type_end + (p_hold_end - p_type_end) * (b / 6.0)
            op = "0.15" if b % 2 == 1 else "1"
            cur_kf.append(f"{fnum(bp, 2)}%{{transform:translateX({fnum(mw + 3, 1)}px);opacity:{op};}}")

        mask_kf.append(f"{fnum(p_hold_end, 2)}%{{width:{fnum(mw, 1)}px;}}")
        # Quick clear before restart
        mask_kf.append(f"{fnum(p_erase_end, 2)}%,100%{{width:0px;}}")
        cur_kf.append(f"{fnum(p_erase_end, 2)}%,100%{{transform:translateX(0px);opacity:1;}}")
        mask_kf.append("}")
        cur_kf.append("}")

        card.add_style(
            "\n".join(mask_kf)
            + "\n"
            + "\n".join(cur_kf)
            + f"\n.ft-mask{{animation:ftMask {fnum(dur)}s steps(1,end) infinite;}}"
            + f"\n.ft-cur{{animation:ftCur {fnum(dur)}s steps(1,end) infinite;}}"
        )
        card.add_reduced_style(
            f".ft-mask{{width:{fnum(mw + 4, 1)}px !important;}}\n"
            f".ft-cur{{transform:translateX({fnum(mw + 4, 1)}px) !important;opacity:1 !important;}}"
        )

    return card.render()


# ---------------------------------------------------------------------------
# Entry Point: Generate All Cards into profile/cards/
# ---------------------------------------------------------------------------

def write_svg(filename: str, svg_content: str) -> Path:
    CARDS_DIR.mkdir(parents=True, exist_ok=True)
    out = CARDS_DIR / filename
    out.write_text(svg_content, encoding="utf-8", newline="\n")
    return out


def main() -> None:
    cfg = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
    icons = json.loads(ICONS_PATH.read_text(encoding="utf-8"))
    fonts = FontEngine(FONTS_DIR)
    data = load_profile_data(cfg)

    mode_lbl = "STATIC" if STATIC_MODE else "ANIMATED"
    print(
        f"[render] Generating {mode_lbl} SVG cards for @{data.username} "
        f"(source={data.data_source}, contribs={data.total_contributions}, "
        f"prs={data.prs}, repos={data.repos}, achievements={len(data.achievements)}, "
        f"avatar_tiles={len(data.avatar_tiles)})"
    )

    outputs: List[Tuple[str, str]] = [
        ("01-header.svg", render_header(cfg, data, fonts, icons)),
        ("02-about-chat.svg", render_about_chat(cfg, data, fonts)),
        ("03-tech-stack.svg", render_tech_stack(cfg, fonts, icons)),
        ("04a-github-stats.svg", render_github_stats(cfg, data, fonts)),
        ("04b-languages.svg", render_languages(cfg, data, fonts)),
        ("05-streak.svg", render_streak(cfg, data, fonts)),
        ("06-contribution-tetris.svg", render_contribution_tetris(cfg, data, fonts)),
        ("07-contribution-activity.svg", render_contribution_activity(cfg, data, fonts)),
        ("08-trophies.svg", render_trophies(cfg, data, fonts)),
        ("09-achievements.svg", render_achievements(cfg, data, fonts)),
        ("10-competitive.svg", render_competitive(cfg, fonts, icons)),
    ]

    # 5 clickable project cards
    for idx, proj in enumerate(cfg["projects"], start=1):
        fname = f"11-project-{idx}-{proj['slug']}.svg"
        outputs.append((fname, render_project_card(proj, idx, fonts, icons)))

    # 7 link buttons
    for idx, link in enumerate(cfg["links"], start=1):
        fname = f"12-link-{idx}-{link['slug']}.svg"
        outputs.append((fname, render_link_button(link, idx, fonts, icons)))

    # Typing footer
    outputs.append(("13-footer.svg", render_footer(cfg, fonts)))

    total_kb = 0.0
    for fname, svg_text in outputs:
        path = write_svg(fname, svg_text)
        kb = path.stat().st_size / 1024.0
        total_kb += kb
        print(f"  ✓ {fname:<40s} {kb:6.1f} KB")

    print(f"[done] Wrote {len(outputs)} valid SVG cards ({total_kb:.1f} KB total) to {CARDS_DIR}")


if __name__ == "__main__":
    main()
