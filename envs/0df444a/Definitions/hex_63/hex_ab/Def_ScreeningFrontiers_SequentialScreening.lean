-- Prove2me | Definitions.hex_63.hex_ab.Def_ScreeningFrontiers_SequentialScreening
-- name    : ScreeningFrontiers_SequentialScreening
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:09.682478+00:00
-- url     : https://prove2.me/theorems/63abb868-bd58-5b56-bef3-4f0ef92a6901
-- title:
--   Sequential screening: dynamic mechanisms, posted prices and increasing dispersion (§5.3)
-- statement:
--   A direct dynamic mechanism $(q(t,\theta),p(t,\theta))$ is feasible if jointly measurable, $q\in[0,1]$, second-period IC, first-period IC $\int(\theta q(t,\theta)-p(t,\theta))g(\theta|t)d\theta\ge\int(\theta q(\hat t,\theta)-p(\hat t,\theta))g(\theta|t)d\theta$, first-period IR, with finite expectations. Objective $E[\lambda(t)U(t)]+E[p]$. A nonrefundable posted price: each ex ante type buys for sure at one price $p^\star$ or not at all. Increasing dispersion: $\log\theta|t\preceq_{disp}\log\theta|t'$ for $t<t'$ via conditional quantiles.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 5.3, pp. 34–36

import Mathlib

open MeasureTheory Set ProbabilityTheory

namespace ScreeningFrontiers

/-- A direct dynamic mechanism (arXiv:2602.20087v2, Section 5.3, p. 34; Courty and Li 2000):
`(t, θ) ↦ (q(t,θ), p(t,θ))`, the allocation probability and the payment as functions of the
reported ex ante type `t` and the reported ex post type `θ`. -/
structure DynMech where
  /-- allocation probability -/
  q : ℝ → ℝ → ℝ
  /-- payment -/
  p : ℝ → ℝ → ℝ

/-- Ex ante expected utility of type `t` who reports `s` in the first period and then reports
truthfully: `∫ (θ q(s,θ) − p(s,θ)) g(θ | t) dθ`, with `κ t` the law of `θ` given `t`. -/
noncomputable def exAnteUtil (κ : Kernel ℝ ℝ) (m : DynMech) (t s : ℝ) : ℝ :=
  ∫ θ, (θ * m.q s θ - m.p s θ) ∂(κ t)

/-- Expected payment of a truthful type `t`. -/
noncomputable def expPay (κ : Kernel ℝ ℝ) (m : DynMech) (t : ℝ) : ℝ :=
  ∫ θ, m.p t θ ∂(κ t)

/-- A feasible dynamic mechanism (arXiv:2602.20087v2, p. 34): jointly measurable, `q ∈ [0,1]`,
second-period IC (`∀ t, θ, θ̂`), first-period IC (`∀ t, t̂`), first-period IR (`∀ t`), with the
integrability that makes every expectation finite. Ex post types range over `Θ`. -/
def DynFeasible (T Θ : Set ℝ) (κ : Kernel ℝ ℝ) (μ : Measure ℝ) (m : DynMech) : Prop :=
  Measurable (fun z : ℝ × ℝ => m.q z.1 z.2) ∧ Measurable (fun z : ℝ × ℝ => m.p z.1 z.2) ∧
    (∀ t ∈ T, ∀ θ ∈ Θ, m.q t θ ∈ Icc (0 : ℝ) 1) ∧
    (∀ t ∈ T, ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ * m.q t θ' - m.p t θ' ≤ θ * m.q t θ - m.p t θ) ∧
    (∀ t ∈ T, ∀ s ∈ T, exAnteUtil κ m t s ≤ exAnteUtil κ m t t) ∧
    (∀ t ∈ T, 0 ≤ exAnteUtil κ m t t) ∧
    (∀ t ∈ T, ∀ s ∈ T, Integrable (fun θ => m.p s θ) (κ t)) ∧
    Integrable (fun t => exAnteUtil κ m t t) μ ∧ Integrable (fun t => expPay κ m t) μ

/-- The principal's objective (main model, p. 11, as used for Proposition 7, p. 36):
`E[λ(t)·U(t)] + E[p]` with `U(t)` the ex ante utility of truthful type `t`. -/
noncomputable def dynObjective (κ : Kernel ℝ ℝ) (μ : Measure ℝ) (lam : ℝ → ℝ) (m : DynMech) : ℝ :=
  ∫ t, (lam t * exAnteUtil κ m t t + expPay κ m t) ∂μ

/-- A nonrefundable posted price (arXiv:2602.20087v2, p. 35): for some price `p⋆`, every ex ante
type either buys the good for sure at `p⋆` regardless of `θ` (`q ≡ 1`, `p ≡ p⋆`) or does not buy
(`q ≡ 0`, `p ≡ 0`). -/
def IsNonrefundablePostedPrice (T : Set ℝ) (m : DynMech) : Prop :=
  ∃ pstar : ℝ, ∀ t ∈ T, (∀ θ, m.q t θ = 1 ∧ m.p t θ = pstar) ∨ (∀ θ, m.q t θ = 0 ∧ m.p t θ = 0)

/-- The conditional quantile `G⁻¹(q | t) = inf {θ : G(θ | t) ≥ q}`. -/
noncomputable def condQuantile (κ : Kernel ℝ ℝ) (t q : ℝ) : ℝ :=
  sInf {θ | ENNReal.ofReal q ≤ κ t (Iic θ)}

/-- Increasing dispersion (arXiv:2602.20087v2, p. 35): `log θ | t ⪯disp log θ | t'` for `t < t'`,
i.e. `F⁻¹_{log θ|t}(q') − F⁻¹_{log θ|t}(q) ≤ F⁻¹_{log θ|t'}(q') − F⁻¹_{log θ|t'}(q)` for `q < q'`;
the quantiles of `log θ` are the logs of the quantiles of `θ`.

**Formalization Note.** Quantile levels are taken in `(0,1)`; the endpoint levels are the limits. -/
def IncreasingDispersion (T : Set ℝ) (κ : Kernel ℝ ℝ) : Prop :=
  ∀ t ∈ T, ∀ t' ∈ T, t < t' → ∀ q q' : ℝ, 0 < q → q < q' → q' < 1 →
    Real.log (condQuantile κ t q') - Real.log (condQuantile κ t q) ≤
      Real.log (condQuantile κ t' q') - Real.log (condQuantile κ t' q)

end ScreeningFrontiers


