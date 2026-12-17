-- Prove2me | Definitions.hex_47.hex_d0.Def_WastefulSignaling_LaborMarket
-- name    : WastefulSignaling_LaborMarket
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:16:32.908595+00:00
-- url     : https://prove2.me/theorems/47d08477-575e-5e09-9a2c-d292790f8f54
-- title:
--   Labor-market values of Section 4: profit, GSV, NSV, PV
-- statement:
--   Gross profit $\alpha\hat\theta x^\gamma-x$; stakes $s=\alpha^{1/(1-\gamma)}(\gamma^{\gamma/(1-\gamma)}-\gamma^{1/(1-\gamma)})$ and $\beta=1/(1-\gamma)$ (footnote 15); $\mathrm{GSV}=sE[\theta^\beta]$, $\mathrm{NSV}=\mathrm{GSV}-E[C(A(\theta),\theta)]$, $\mathrm{PV}=s(E\theta)^\beta$ for a type distribution $\mu$.
--
--   **Formalization Note** Expectations are Bochner integrals; statements using them assume $E[\theta^\beta]<\infty$.
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Section 4, pp. 11–12 (PDF pp. 12–13), footnote 15

import Mathlib

open MeasureTheory
open scoped ENNReal

namespace WastefulSignaling

/-!
# The labor-market values of Section 4

Frankel and Kartik, *How Wasteful is Signaling?*, arXiv:2601.14454v3, Section 4, pp. 11–12
(PDF pp. 12–13) and footnote 15.

A hiring firm that invests `x ≥ 0` in an agent of type `θ` earns gross profit `αθx^γ − x`
(`α > 0`, `γ ∈ (0,1)`). Given expected type `θ̂` the optimal profit is `s θ̂^β` with
`β = 1/(1 − γ)` and `s = α^{1/(1−γ)} (γ^{γ/(1−γ)} − γ^{1/(1−γ)})` (footnote 15).

**Formalization Note.** Expectations are Bochner integrals over a type distribution `μ`; every
statement using them assumes `E[θ^β] < ∞` (integrability), as the paper does.
-/

/-- The firm's gross profit `αθ̂x^γ − x` (8), at believed (expected) type `θ̂`. -/
noncomputable def firmProfit (α γ θhat x : ℝ) : ℝ := α * θhat * x ^ γ - x

/-- The stakes `s = α^{1/(1−γ)} (γ^{γ/(1−γ)} − γ^{1/(1−γ)})` of footnote 15. -/
noncomputable def laborStakes (α γ : ℝ) : ℝ :=
  α ^ (1 / (1 - γ)) * (γ ^ (γ / (1 - γ)) - γ ^ (1 / (1 - γ)))

/-- The benefit elasticity `β = 1/(1 − γ)` (p. 12). -/
noncomputable def laborElasticity (γ : ℝ) : ℝ := 1 / (1 - γ)

/-- Gross separation value `GSV = s E[θ^β]` (p. 12). -/
noncomputable def gsv (μ : Measure ℝ) (s β : ℝ) : ℝ := s * ∫ θ, θ ^ β ∂μ

/-- Net separation value `NSV = GSV − E[C(A(θ), θ)]` (p. 12). -/
noncomputable def nsv (μ : Measure ℝ) (s β : ℝ) (C : ℝ → ℝ → ℝ≥0∞) (A : ℝ → ℝ) : ℝ :=
  gsv μ s β - ∫ θ, (C (A θ) θ).toReal ∂μ

/-- Pooling value `PV = s (E[θ])^β` (p. 12). -/
noncomputable def pv (μ : Measure ℝ) (s β : ℝ) : ℝ := s * (∫ θ, θ ∂μ) ^ β

end WastefulSignaling


