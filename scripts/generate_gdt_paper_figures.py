#!/usr/bin/env python3
"""
Generate 2 publication-grade vector figures (PDF + 300-DPI PNG) for the
arXiv cs.LO paper on the Lean 4 formalization of the General Divisor Theorem.
"""
from __future__ import annotations

import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "paper" / "figures"
OUT.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9.2,
    "axes.titlesize": 10.2,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.2,
    "axes.edgecolor": "#334155",
    "axes.linewidth": 0.9,
    "xtick.labelsize": 8.4,
    "ytick.labelsize": 8.4,
    "legend.fontsize": 7.9,
    "figure.dpi": 300,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.10,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

NAVY = "#0F2A4A"
BLUE = "#1D6FD8"
TEAL = "#0D9488"
AMBER = "#D97706"
SLATE = "#475569"
LIGHT_BG = "#F8FAFC"
BORDER = "#CBD5E1"
PURPLE = "#6D28D9"


def draw_node(ax, x, y, w, h, title, body, fc, ec, hdr_h=0.32, fs_t=8.0, fs_b=7.0):
    outer = FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.02,rounding_size=0.08",
                           facecolor=fc, edgecolor=ec, linewidth=1.25, zorder=2)
    ax.add_patch(outer)
    hdr = FancyBboxPatch((x, y + h - hdr_h), w, hdr_h, boxstyle="round,pad=0.02,rounding_size=0.08",
                         facecolor=ec, edgecolor=ec, linewidth=1.0, zorder=3)
    ax.add_patch(hdr)
    ax.text(x + w / 2, y + h - hdr_h / 2, title, ha="center", va="center",
            color="#FFFFFF", fontsize=fs_t, fontweight="bold", zorder=4)
    ax.text(x + w / 2, y + (h - hdr_h) / 2, body, ha="center", va="center",
            color="#0F172A", fontsize=fs_b, linespacing=1.32, zorder=4)


def arrow(ax, x1, y1, x2, y2, color=SLATE, rad=0.0, lw=1.35):
    arr = FancyArrowPatch((x1, y1), (x2, y2),
                          connectionstyle=f"arc3,rad={rad}",
                          arrowstyle="-|>,head_length=5.5,head_width=3.2",
                          color=color, linewidth=lw, zorder=5)
    ax.add_patch(arr)


def make_fig1_dag() -> None:
    fig, ax = plt.subplots(figsize=(11.6, 5.25))
    ax.set_xlim(0, 11.6)
    ax.set_ylim(0, 5.45)
    ax.axis("off")

    ax.text(5.80, 5.22, "Modular Proof Architecture (DAG) & Bidirectional Specification Bridge in Lean 4 (v4.21.0)",
            ha="center", va="center", fontsize=11.0, fontweight="bold", color=NAVY)
    ax.text(5.80, 4.92, "7 production modules (2,311 LOC · 60 top-level theorems · 0 sorry · 0 custom axioms · 18/18 audited via #print axioms)",
            ha="center", va="center", fontsize=8.1, color=SLATE)

    # Layer 1: Root arithmetic core
    draw_node(ax, 0.20, 2.35, 2.60, 1.55,
              "GeneralDivisorTheorem.lean",
              "861 LOC · 18 theorems · 6 defs\n• rad = d · R, coprime(m, R)\n• Inadmissible empty criterion\n• Minimal period T_min = lcm(m, rad N)\n• Specializations & C_factor",
              "#EFF6FF", BLUE)

    # Layer 2a (Top branch): Density pipeline
    draw_node(ax, 3.25, 3.35, 2.35, 1.15,
              "DensityBridge.lean",
              "343 LOC · 13 theorems\n• Affine bijection on ZMod R\n• countOnePeriod = φ(R)\n• gdt_count_per_period",
              "#F0FDFA", TEAL)

    draw_node(ax, 6.00, 3.35, 2.35, 1.15,
              "DensityCount.lean",
              "271 LOC · 7 theorems\n• Block invariance\n• C(q·T_min + s) =\n  q·φ(R) + C(s)",
              "#F0FDFA", TEAL)

    draw_node(ax, 8.75, 3.35, 2.65, 1.15,
              "DensityLimit.lean",
              "340 LOC · 7 theorems\n• density_error_bound (≤ T²)\n• density_rate_error_bound (≤ T/X)\n• density_limit (Filter.Tendsto)",
              "#F0FDFA", TEAL)

    # Layer 2b (Middle branch): Correction identity + Unified GDTMain
    draw_node(ax, 3.25, 1.85, 2.35, 1.05,
              "CorrectionBridge.lean",
              "71 LOC · 2 theorems\n• φ(rad N) = φ(d)·φ(R)\n• gdt_correction_identity",
              "#FFFBEB", AMBER)

    draw_node(ax, 6.00, 1.85, 2.35, 1.05,
              "GDTMain.lean",
              "109 LOC · 3 theorems\n• Exact dichotomy (adm/inadm)\n• general_divisor_theorem",
              "#EFF6FF", NAVY)

    # Layer 2c (Parallel bridge): VolkanBridge
    draw_node(ax, 8.75, 1.65, 2.65, 1.35,
              "VolkanBridge.lean",
              "318 LOC · 10 theorems · 10 defs\n• Functional API ↔ Prime-Support\n  Finset Spec (d, R, T_min, S)\n• Kernel benchmarks: (18,2,1), (5,6,2)",
              "#F5F3FF", PURPLE)

    # Bottom verification gate: Audit.lean + CI
    draw_node(ax, 0.20, 0.22, 11.20, 1.02,
              "Audit.lean & Automated GitHub Actions Kernel Gate (lake build && lake env lean Audit.lean)",
              "18 headline theorems audited via #print axioms (8 core GDT + 10 bidirectional bridge theorems)\nAllowed axiom set strictly enforced: [propext, Classical.choice, Quot.sound]  ·  0 sorryAx  ·  0 custom axioms  ·  0 native_decide",
              "#F1F5F9", NAVY, hdr_h=0.31, fs_t=8.2, fs_b=7.5)

    # Dependency arrows
    arrow(ax, 2.82, 3.45, 3.23, 3.85, TEAL, rad=-0.05)
    arrow(ax, 5.62, 3.92, 5.98, 3.92, TEAL)
    arrow(ax, 8.37, 3.92, 8.73, 3.92, TEAL)

    arrow(ax, 2.82, 2.75, 3.23, 2.40, AMBER, rad=0.05)
    arrow(ax, 5.62, 2.37, 5.98, 2.37, NAVY)
    # DensityLimit -> GDTMain (cleanly clears VolkanBridge top edge)
    arrow(ax, 8.75, 3.38, 8.37, 2.78, NAVY, rad=0.08)

    # GeneralDivisorTheorem -> VolkanBridge (clean orthogonal corridor BELOW CorrectionBridge & GDTMain)
    ax.plot([1.50, 1.50, 8.55], [2.33, 1.48, 1.48], color=PURPLE, lw=1.35, zorder=4)
    ax.plot([8.55, 8.55], [1.48, 1.90], color=PURPLE, lw=1.35, zorder=4)
    arrow(ax, 8.55, 1.90, 8.73, 1.90, PURPLE, lw=1.35)

    # GDTMain & VolkanBridge -> Audit.lean
    arrow(ax, 7.18, 1.83, 7.18, 1.26, NAVY, lw=1.45)
    arrow(ax, 10.05, 1.63, 10.05, 1.26, PURPLE, lw=1.45)

    fig.savefig(OUT / "fig1_module_dag.pdf")
    fig.savefig(OUT / "fig1_module_dag.png", dpi=300)
    plt.close(fig)


def compute_counts(N: int, m: int, a: int, X_max: int) -> tuple[np.ndarray, np.ndarray]:
    xs = np.arange(1, X_max + 1)
    counts = np.zeros(X_max, dtype=np.int64)
    c = 0
    a_mod = a % m
    for n in range(X_max):
        if (n % m == a_mod) and math.gcd(n, N) == 1:
            c += 1
        counts[n] = c
    return xs, counts


def make_fig2_convergence() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.15))

    # Panel (a): Benchmark 1: N=18, m=2, a=1 -> d=2, R=3, T_min=6, phi(R)=2, delta = 2/6 = 1/3
    xs1, cnt1 = compute_counts(18, 2, 1, 120)
    emp1 = cnt1 / xs1
    delta1 = 2.0 / 6.0
    T1 = 6.0
    env_hi = delta1 + T1 / xs1
    env_lo = np.maximum(0.0, delta1 - T1 / xs1)

    ax1.set_facecolor(LIGHT_BG)
    ax1.fill_between(xs1, env_lo, env_hi, color="#DBEAFE", alpha=0.65, label=r"Certified envelope $\delta \pm T_{\min}/X$", zorder=1)
    ax1.plot(xs1, env_hi, color=BLUE, ls="--", lw=1.0, zorder=2)
    ax1.plot(xs1, env_lo, color=BLUE, ls="--", lw=1.0, zorder=2)
    ax1.axhline(delta1, color=NAVY, ls=":", lw=1.25, label=r"Exact limit $\delta = \varphi(3)/6 = 1/3$", zorder=3)
    ax1.plot(xs1, emp1, color=TEAL, lw=1.6, label=r"Empirical density $C(X)/X$", zorder=4)
    mults1 = xs1[xs1 % 6 == 0]
    ax1.scatter(mults1, emp1[xs1 % 6 == 0], s=14, color=NAVY, zorder=5, label=r"Period multiples $X = q \cdot T_{\min}$ (exact)")
    ax1.set_xlim(1, 120)
    ax1.set_ylim(0.0, 0.85)
    ax1.set_xlabel("Cutoff $X$")
    ax1.set_ylabel(r"Empirical Density $C(X)/X$")
    ax1.set_title(r"(a) Benchmark 1: $N=18, m=2, a=1$ ($T_{\min}=6, \delta=1/3$)")
    ax1.grid(True, ls="--", alpha=0.4)
    ax1.legend(loc="upper right", frameon=True, facecolor="#FFFFFF", edgecolor=BORDER, fontsize=7.4)

    # Panel (b): Benchmark 2: N=5, m=6, a=2 -> d=1, R=5, T_min=30, phi(R)=4, delta = 4/30 = 2/15
    xs2, cnt2 = compute_counts(5, 6, 2, 600)
    emp2 = cnt2 / xs2
    delta2 = 4.0 / 30.0
    T2 = 30.0
    err2 = np.abs(emp2 - delta2)
    bound2 = T2 / xs2

    ax2.set_facecolor(LIGHT_BG)
    # Plot nonzero errors cleanly on log-log scale
    nz = err2 > 1e-15
    ax2.loglog(xs2, bound2, color=BLUE, lw=1.9, ls="--", label=r"Proven bound $T_{\min}/X = 30/X$ (density_rate_error_bound)", zorder=4)
    ax2.loglog(xs2[nz], err2[nz], color=TEAL, lw=1.2, alpha=0.9, label=r"Observed $|C(X)/X - 2/15|$ (zero at $X = 30q$)", zorder=3)
    ax2.fill_between(xs2, 1e-5, bound2, color="#DBEAFE", alpha=0.35, zorder=1)
    ax2.set_xlim(1, 600)
    ax2.set_ylim(1e-4, 45)
    ax2.set_xlabel("Cutoff $X$ (log scale)")
    ax2.set_ylabel(r"Absolute Density Error $|C(X)/X - \delta|$ (log)")
    ax2.set_title(r"(b) Benchmark 2: $N=5, m=6, a=2$ ($T_{\min}=30, \delta=2/15$)")
    ax2.grid(True, which="both", ls="--", alpha=0.35)
    ax2.legend(loc="lower left", frameon=True, facecolor="#FFFFFF", edgecolor=BORDER, fontsize=7.3)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(OUT / "fig2_finite_convergence.pdf")
    fig.savefig(OUT / "fig2_finite_convergence.png", dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    make_fig1_dag()
    make_fig2_convergence()
    print(f"Generated 2 publication-grade vector figures in {OUT}")
