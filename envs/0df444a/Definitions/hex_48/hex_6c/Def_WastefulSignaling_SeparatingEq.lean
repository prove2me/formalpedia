-- Prove2me | Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
-- name    : WastefulSignaling_SeparatingEq
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:40.512202+00:00
-- url     : https://prove2.me/theorems/486c7f0a-9ffb-551a-b8f8-28c90b8f7765
-- title:
--   Separating equilibria and the separating ODE (12)
-- statement:
--   A (mixed) strategy is a measurable $\alpha:\Theta\to\Delta(\mathbb R_{\ge0})$. It is a **separating equilibrium** if there is a measurable belief map $\hat\theta:\mathbb R_{\ge0}\to\Theta$ with (1) $\hat\theta(a)=\theta$ for $\alpha(\theta)$-a.e. $a$, and (2) $V(\theta)-C(a,\theta)\ge V(\hat\theta(a'))-C(a',\theta)$ for every $\theta\in\Theta$, $\alpha(\theta)$-a.e. $a$ and all $a'\ge0$. A pure strategy $A$ is $\alpha(\theta)=\delta_{A(\theta)}$. `SolvesSeparatingODE` is the boundary-value problem: $A:\Theta\to\mathbb R_{\ge0}$ continuous, $A(0)=0$, and on $(0,\bar\theta)$, $A>0$ and $A'(\theta)=V'(\theta)/C_a(A(\theta),\theta)$ (12).
--
--   **Formalization Note** Incentive compatibility is written $V(\hat\theta(a'))+C(a,\theta)\le V(\theta)+C(a',\theta)$ in $[0,\infty]$, equivalent to the printed inequality with $V\ge0$ including infinite costs. $A>0$ at interior types is where $C_a(A(\theta),\theta)$ is defined by Assumption 1.
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Appendix A, p. 19 (PDF p. 20); Equation (1), p. 4 (PDF p. 5)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1

open Set MeasureTheory
open scoped ENNReal

namespace WastefulSignaling

/-!
# Separating equilibria

Frankel and Kartik, *How Wasteful is Signaling?*, arXiv:2601.14454v3, Appendix A, p. 19
(PDF p. 20), and Equation (1)/(12), p. 4 (PDF p. 5) and p. 19 (PDF p. 20).

**Formalization Note.**
* A (mixed) strategy is `α : ℝ → Measure ℝ`; on every type `θ ∈ Θ` it is a probability measure
  on actions carried by `ℝ≥0` (`α θ (Iio 0) = 0`), and `θ ↦ α θ` restricted to `Θ` is measurable
  (Giry σ-algebra), as on p. 19.
* The belief map `θ̂ : ℝ≥0 → Θ` is a measurable `θhat : ℝ → ℝ` with `θhat a ∈ Θ` for `a ≥ 0`
  (its values at negative actions are irrelevant).
* Incentive compatibility `V(θ) − C(a, θ) ≥ V(θ̂(a')) − C(a', θ)` is written in `ℝ≥0∞` as
  `V(θ̂(a')) + C(a, θ) ≤ V(θ) + C(a', θ)`. Since `V ≥ 0` on `Θ` this is the printed inequality
  with the extended-real convention, including the cases where a cost is `∞` (only type `0` can
  have infinite costs).
* A pure strategy `A` is the strategy `θ ↦ δ_{A θ}`.
* `SolvesSeparatingODE` is the boundary-value problem (12) with `A(0) = 0`: `A : Θ → ℝ≥0`
  continuous, and on `(0, θ̄)` differentiable with `A' = V'/C_a(A, θ)`. Since Assumption 1 defines
  `C_a(a, θ)` only for `a > 0`, the equation is required where it is defined, i.e. together with
  `A(θ) > 0` at interior types (Proposition 2 shows every separating strategy has this property).
-/

/-- A (mixed) strategy `α` defines a separating equilibrium (Appendix A, p. 19): there is a
measurable belief map `θ̂ : ℝ≥0 → Θ` with (1) separation, `θ̂(a) = θ` for `α(θ)`-a.e. `a`, and
(2) incentive compatibility, `V(θ) − C(a, θ) ≥ V(θ̂(a')) − C(a', θ)` for every `θ ∈ Θ`,
`α(θ)`-a.e. `a` and all `a' ≥ 0`. -/
def IsSeparatingEq (θbar : ℝ≥0∞) (V : ℝ → ℝ) (C : ℝ → ℝ → ℝ≥0∞) (α : ℝ → Measure ℝ) : Prop :=
  (∀ θ ∈ typeSpace θbar, IsProbabilityMeasure (α θ) ∧ α θ (Iio 0) = 0) ∧
  Measurable (fun θ : typeSpace θbar => α θ) ∧
  ∃ θhat : ℝ → ℝ, Measurable θhat ∧ (∀ a, 0 ≤ a → θhat a ∈ typeSpace θbar) ∧
    (∀ θ ∈ typeSpace θbar, ∀ᵐ a ∂(α θ), θhat a = θ) ∧
    (∀ θ ∈ typeSpace θbar, ∀ᵐ a ∂(α θ), ∀ a', 0 ≤ a' →
      ENNReal.ofReal (V (θhat a')) + C a θ ≤ ENNReal.ofReal (V θ) + C a' θ)

/-- The pure strategy `A : Θ → ℝ≥0` (i.e. `α(θ) = δ_{A(θ)}`) is a separating equilibrium. -/
def IsSeparatingEqPure (θbar : ℝ≥0∞) (V : ℝ → ℝ) (C : ℝ → ℝ → ℝ≥0∞) (A : ℝ → ℝ) : Prop :=
  IsSeparatingEq θbar V C (fun θ => Measure.dirac (A θ))

/-- `A` solves the boundary-value problem (1)/(12): `A : Θ → ℝ≥0` is continuous, `A(0) = 0`, and
for every interior type `A(θ) > 0` (where `C_a` is defined) and `A'(θ) = V'(θ)/C_a(A(θ), θ)`. -/
def SolvesSeparatingODE (θbar : ℝ≥0∞) (V : ℝ → ℝ) (C : ℝ → ℝ → ℝ≥0∞) (A : ℝ → ℝ) : Prop :=
  ContinuousOn A (typeSpace θbar) ∧ A 0 = 0 ∧ (∀ θ ∈ typeSpace θbar, 0 ≤ A θ) ∧
  ∀ θ ∈ interiorTypes θbar,
    0 < A θ ∧ HasDerivAt A (deriv V θ / costDerivA C (A θ) θ) θ

end WastefulSignaling


