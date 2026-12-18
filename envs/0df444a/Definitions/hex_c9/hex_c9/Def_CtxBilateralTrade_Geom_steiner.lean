-- Prove2me | Definitions.hex_c9.hex_c9.Def_CtxBilateralTrade_Geom_steiner
-- name    : CtxBilateralTrade_Geom_steiner
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:24:43.084477+00:00
-- url     : https://prove2.me/theorems/c9c9a5c8-8af9-52a3-9b0d-97a259bcb088
-- title:
--   Steiner potentials, projections, widths and orthogonal half-spaces
-- statement:
--   Work in $\mathbb R^d$ (`EuclideanSpace ℝ (Fin d)`) with Lebesgue measure and the closed unit ball $\mathbb B=\{w:\|w\|_2\le1\}$. The Steiner potential of a set $K$ at scale $z$ is $\mathrm{Vol}(K+z\mathbb B)$, with the Minkowski sum $K+z\mathbb B=\{y+zw : y\in K, w\in\mathbb B\}$, valued in $[0,\infty]$. The projection of $K$ along $x$ is $\mathrm{proj}(K,x)=\{\langle v,x\rangle : v\in K\}$, its ends are $\underline k=\inf\mathrm{proj}(K,x)$ and $\overline k=\sup\mathrm{proj}(K,x)$ (the min and max for nonempty compact $K$), and $\mathrm{width}(K,x)=\overline k-\underline k$. A half-space orthogonal to $x$ is one of $\{\langle v,x\rangle\le c\}$, $\{\langle v,x\rangle< c\}$, $\{\langle v,x\rangle\ge c\}$, $\{\langle v,x\rangle> c\}$.
-- source:
--   Cosson, Fusco, Gupta, Leonardi, Paes Leme and Russo, Contextual Online Bilateral Trade, arXiv:2602.12903v1, Section 2 (Steiner Potentials, Confidence Regions), p. 7 (PDF p. 8)

import Mathlib

open scoped RealInnerProductSpace Pointwise

namespace CtxBilateralTrade

/-- The ambient space `ℝ^d` with the Euclidean inner product and Lebesgue measure. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The closed unit `ℓ₂` ball `𝔹 = {w ∈ ℝ^d : ‖w‖₂ ≤ 1}`. -/
def unitBall (d : ℕ) : Set (Euc d) := Metric.closedBall 0 1

/-- The Steiner potential of a set `K` at scale `z`: the (Lebesgue, outer) volume of the
Minkowski sum `K + z𝔹 = {y + z w | y ∈ K, w ∈ 𝔹}`, valued in `ℝ≥0∞`. -/
noncomputable def steiner {d : ℕ} (K : Set (Euc d)) (z : ℝ) : ENNReal :=
  MeasureTheory.volume (K + z • unitBall d)

/-- The projection of `K` along the direction `x`: `proj(K, x) = {⟨v, x⟩ | v ∈ K}`. -/
def proj {d : ℕ} (K : Set (Euc d)) (x : Euc d) : Set ℝ :=
  (fun v => ⟪v, x⟫) '' K

/-- The lower end `min_{v ∈ K} ⟨v, x⟩` of the projection interval (meaningful for nonempty
compact `K`, where it is attained). -/
noncomputable def projLow {d : ℕ} (K : Set (Euc d)) (x : Euc d) : ℝ := sInf (proj K x)

/-- The upper end `max_{v ∈ K} ⟨v, x⟩` of the projection interval (meaningful for nonempty
compact `K`, where it is attained). -/
noncomputable def projHigh {d : ℕ} (K : Set (Euc d)) (x : Euc d) : ℝ := sSup (proj K x)

/-- `width(K, x) = max_{v ∈ K} ⟨v, x⟩ - min_{v ∈ K} ⟨v, x⟩` (meaningful for nonempty compact
`K`). -/
noncomputable def width {d : ℕ} (K : Set (Euc d)) (x : Euc d) : ℝ :=
  projHigh K x - projLow K x

/-- `H` is a (closed or open) half-space bounded by a hyperplane orthogonal to `x`. -/
def IsHalfSpaceOrth {d : ℕ} (x : Euc d) (H : Set (Euc d)) : Prop :=
  ∃ c : ℝ, H = {v | ⟪v, x⟫ ≤ c} ∨ H = {v | ⟪v, x⟫ < c} ∨
    H = {v | c ≤ ⟪v, x⟫} ∨ H = {v | c < ⟪v, x⟫}

end CtxBilateralTrade


