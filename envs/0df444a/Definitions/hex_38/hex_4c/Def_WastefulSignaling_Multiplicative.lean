-- Prove2me | Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative
-- name    : WastefulSignaling_Multiplicative
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:21:13.103465+00:00
-- url     : https://prove2.me/theorems/384ca095-a2f5-5e6b-bed0-dd5d5ebb51a0
-- title:
--   Multiplicative costs, strain elasticity and the weights G_θ
-- statement:
--   A **multiplicative environment** has $V=sB$ with stakes $s>0$ and $C(a,\theta)=D(a)S(\theta)$ with difficulty $D:\mathbb R_{\ge0}\to\mathbb R_{\ge0}$ and strain $S:\Theta\to\mathbb R_{>0}\cup\{\infty\}$ ($0\cdot\infty=0$), satisfying Assumption 1. The **strain elasticity** is $\tilde\sigma(\theta)=-\theta S'(\theta)/S(\theta)$. For $\theta>0$, $G_\theta(t)=\frac{B(t)/S(t)}{B(\theta)/S(\theta)}$ on $[0,\theta]$ with density $g_\theta(t)=\frac{(B/S)'(t)}{B(\theta)/S(\theta)}$.
--
--   **Formalization Note** `mulCost D S a θ = ofReal (D a) * S θ` in $[0,\infty]$; `IsMultiplicativeEnv θ̄ s B D S` bundles $s>0$, $D\ge0$, $S\ne0$ and Assumption 1 for $(sB, DS)$.
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Section 3, p. 6 (PDF p. 7); G_θ, p. 8 and footnote 10, p. 9

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio

open scoped ENNReal

namespace WastefulSignaling

/-!
# Multiplicative costs: stakes, difficulty, strain, elasticities and the weights `G_θ`

Frankel and Kartik, *How Wasteful is Signaling?*, arXiv:2601.14454v3, Section 3, p. 6
(PDF p. 7), Equation (3); and `G_θ`, pp. 8–9 (PDF pp. 9–10) with footnote 10.

**Formalization Note.**
* `mulCost D S a θ = D(a) · S(θ)` with `D : ℝ≥0 → ℝ≥0` and `S : Θ → ℝ>0 ∪ {∞}` computed in
  `ℝ≥0∞`, where `0 · ∞ = 0` is exactly the convention of footnote 6.
* `IsMultiplicativeEnv θ̄ s B D S` is the environment `V = s·B`, `C = D·S` of Section 3 with
  `s > 0`, `D ≥ 0` on `ℝ≥0`, `S ≠ 0` on `Θ`, and Assumption 1 for `(θ̄, sB, DS)`. Every property
  listed after (3) (`D(0) = 0`, `D' > 0`, `S' < 0`, `S(0) = lim S`, …) is a consequence.
* `strainElasticity S θ = −θ S'(θ)/S(θ)`, computed on the real part of `S`; it is only used at
  interior types, where `S` is finite and positive.
* `wasteWeightCDF B S θ t = (B(t)/S(t))/(B(θ)/S(θ))` is `G_θ(t)`; at `t = 0` with `S(0) = ∞` the
  real part `toReal ∞ = 0` makes the quotient `0 = B(0)/∞`, as in the paper.
  `wasteWeightDensity B S θ t = (B/S)'(t)/(B(θ)/S(θ))` is its density `g_θ` (footnote 10).
-/

/-- Multiplicative cost `C(a, θ) = D(a) · S(θ)` (Equation (3), p. 6), with `0 · ∞ = 0`. -/
noncomputable def mulCost (D : ℝ → ℝ) (S : ℝ → ℝ≥0∞) : ℝ → ℝ → ℝ≥0∞ :=
  fun a θ => ENNReal.ofReal (D a) * S θ

/-- A multiplicative environment (Section 3, p. 6): stakes `s > 0`, benefit `V = s·B`,
difficulty `D : ℝ≥0 → ℝ≥0`, strain `S : Θ → ℝ>0 ∪ {∞}`, cost `C = D·S`, and Assumption 1. -/
def IsMultiplicativeEnv (θbar : ℝ≥0∞) (s : ℝ) (B D : ℝ → ℝ) (S : ℝ → ℝ≥0∞) : Prop :=
  0 < s ∧ (∀ a, 0 ≤ a → 0 ≤ D a) ∧ (∀ θ ∈ typeSpace θbar, S θ ≠ 0) ∧
  Assumption1 θbar (fun θ => s * B θ) (mulCost D S)

/-- The strain elasticity `σ̃(θ) = −d ln S(θ)/d ln θ = −θ S'(θ)/S(θ)` (p. 6). -/
noncomputable def strainElasticity (S : ℝ → ℝ≥0∞) (θ : ℝ) : ℝ :=
  -(θ * deriv (fun t => (S t).toReal) θ / (S θ).toReal)

/-- `G_θ(t) = (B(t)/S(t)) / (B(θ)/S(θ))` (p. 8). -/
noncomputable def wasteWeightCDF (B : ℝ → ℝ) (S : ℝ → ℝ≥0∞) (θ t : ℝ) : ℝ :=
  (B t / (S t).toReal) / (B θ / (S θ).toReal)

/-- The density `g_θ(t) = (B/S)'(t) / (B(θ)/S(θ))` of `G_θ` (footnote 10, p. 9). -/
noncomputable def wasteWeightDensity (B : ℝ → ℝ) (S : ℝ → ℝ≥0∞) (θ t : ℝ) : ℝ :=
  deriv (fun u => B u / (S u).toReal) t / (B θ / (S θ).toReal)

end WastefulSignaling


