"""Pytest verification suite covering Backends A, B, and C (runs cleanly under pytest -W error)."""

from __future__ import annotations

import json
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent


def test_backend_b_zero_float() -> None:
    proc = subprocess.run(
        [sys.executable, "-u", str(ROOT / "src" / "verify_zero_float.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "[BACKEND B PASS]" in proc.stdout
    assert "AST=(0, 0, 0, 0)" in proc.stdout
    data = json.loads((ROOT / "cert" / "backend_b_summary.json").read_text(encoding="utf-8"))
    assert data["ast_audit"] == [0, 0, 0, 0]
    assert data["total_checks"] >= 600


def test_backend_a_intervals() -> None:
    proc = subprocess.run(
        [sys.executable, "-u", str(ROOT / "src" / "verify_intervals.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "[BACKEND A PASS]" in proc.stdout
    data = json.loads((ROOT / "cert" / "backend_a_summary.json").read_text(encoding="utf-8"))
    c_star = float(data["A1_constants"]["c_star"][0])
    c_star2 = float(data["A1_constants"]["c_star2"][0])
    c_no = float(data["A1_constants"]["c_no_star"][0])
    assert 0.8087 < c_star < 0.8088
    assert 0.8113 < c_star2 < 0.8114
    assert 0.9901 < c_no < 0.9902


def test_backend_c_lean_zero_forbidden_axioms() -> None:
    lean_bin = shutil.which("lean")
    if lean_bin is None:
        return
    proc = subprocess.run(
        [lean_bin, "-DwarningAsError=true", str(ROOT / "lean" / "ThreeStateHypercontractivity.lean")],
        capture_output=True,
        text=True,
        check=True,
    )
    combined = proc.stdout + proc.stderr
    for forbidden in ("sorryAx", "Classical.choice", "Lean.ofReduceBool"):
        assert forbidden not in combined, f"Forbidden axiom {forbidden} found in Lean output"
    assert combined.count("ThreeStateHypercontractivity.") >= 25


def test_hybrid_band_mechanism_switch() -> None:
    data = json.loads((ROOT / "cert" / "backend_a_summary.json").read_text(encoding="utf-8"))
    by_name = {b["name"]: b for b in data["A2_regime_benchmarks"]["benchmarks"]}
    assert by_name["hybrid_band_low_a"]["mechanism"] == "LOC"
    assert by_name["hybrid_band_high_a"]["mechanism"] == "NL"
    assert by_name["pure_local_small_a"]["mechanism"] == "LOC"
    assert by_name["pure_nonlocal_large_a"]["mechanism"] == "NL"


def test_nonlocal_separation_witness() -> None:
    data = json.loads((ROOT / "cert" / "backend_a_summary.json").read_text(encoding="utf-8"))
    sep = data["A4_nonlocal_separation"]
    assert float(sep["ratio_23_iv"][0]) > 1.09
    assert float(sep["sig2_8_minus_1_49_iv"][0]) > 0.001


def test_nonodd_witnesses() -> None:
    data = json.loads((ROOT / "cert" / "backend_a_summary.json").read_text(encoding="utf-8"))
    ws = data["A3_nonodd_witnesses"]["witnesses"]
    assert len(ws) == 2
    for w in ws:
        assert float(w["normalized_lsi_deficit_iv"][0]) > 0.0
