-- Prove2me | Definitions.hex_86.hex_03.Def_ScreeningFrontiers_Taxation
-- name    : ScreeningFrontiers_Taxation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:44.908915+00:00
-- url     : https://prove2.me/theorems/8603e3f6-50a2-5eb6-b2cb-76a33448401e
-- title:
--   Optimal taxation with ordeals: feasibility and welfare (§5.2)
-- statement:
--   A mechanism $t\mapsto((l(t),y(t)),T(t))$ is feasible if it is measurable, maps into $X$, is IC for the payoff $l-\psi(l,y,t)-T$ and satisfies the budget constraint $E[T]\ge E$ (no IR). The government's objective is $E[\lambda(t)(l-\psi(l,y,t)-T)]$.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 5.2, p. 32

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms

open MeasureTheory Set

namespace ScreeningFrontiers

/-- A feasible tax-and-ordeal mechanism (arXiv:2602.20087v2, Section 5.2, p. 32):
`t ↦ ((l(t), y(t)), T(t))` (allocation `alloc`, tax `pay`), measurable, with allocations in `X`,
incentive compatible for the payoff `u((l,y),t) − T`, and budget balanced:
`E[T(t)] ≥ E`. There is no IR constraint. -/
def TaxFeasible (u : ℝ × ℝ → ℝ → ℝ) (T : Set ℝ) (X : Set (ℝ × ℝ)) (μ : Measure ℝ) (E : ℝ)
    (m : Mech (ℝ × ℝ)) : Prop :=
  Regular u μ m ∧ RangeIn T X m ∧ IC u T m ∧ E ≤ ∫ t, m.pay t ∂μ

/-- The government's weighted welfare `E[λ(t)(l(t) − ψ(l(t),y(t),t) − T(t))]`. -/
noncomputable def taxObjective (u : ℝ × ℝ → ℝ → ℝ) (μ : Measure ℝ) (lam : ℝ → ℝ)
    (m : Mech (ℝ × ℝ)) : ℝ :=
  ∫ t, lam t * (u (m.alloc t) t - m.pay t) ∂μ

end ScreeningFrontiers


