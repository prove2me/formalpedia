-- Prove2me | Definitions.hex_a5.hex_b6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingWindowNatural
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityForcingWindowNatural
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:49:51.053991+00:00
-- url     : https://prove2.me/theorems/a5b62445-1bfb-5135-985b-d866cef5a588
-- title:
--   Twice continuous differentiability of the whole-line elliptic resolver
-- statement:
--   For every bounded uniformly continuous function $f\colon\mathbb R\to\mathbb R$ satisfying $f(x)\ge0$ for every $x\in\mathbb R$, the frozen elliptic resolver $\mathcal E$ satisfies
--   $$
--   \mathcal E f\in C^2(\mathbb R).
--   $$
--
--   This auxiliary regularity result provides a continuous classical second derivative of the resolved signal on the whole line under the stated source assumptions.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityForcingWindowNatural.lean, lines 24-50, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The whole-line frozen elliptic resolver is `C²` for every nonnegative
bounded uniformly continuous source.  The second derivative is continuous
by the resolver ODE. -/
theorem frozenElliptic_contDiff_two_of_cunifBdd_nonneg
    (p : CMParams) {f : ℝ → ℝ}
    (hf : IsCUnifBdd f) (hf0 : ∀ x, 0 ≤ f x) :
    ContDiff ℝ 2 (frozenElliptic p f) := by
  have hdiff : Differentiable ℝ (frozenElliptic p f) :=
    frozenElliptic_differentiable p hf hf0
  have hderivDiff : Differentiable ℝ (deriv (frozenElliptic p f)) :=
    fun x => frozenElliptic_deriv_differentiableAt p hf hf0 x
  have hsecondCont : Continuous (deriv (deriv (frozenElliptic p f))) := by
    have hsecondEq :
        deriv (deriv (frozenElliptic p f)) =
          fun x => frozenElliptic p f x - (f x) ^ p.γ := by
      funext x
      exact frozenElliptic_deriv_deriv_eq p hf hf0 x
    rw [hsecondEq]
    exact
      (frozenElliptic_continuous p hf hf0).sub
        (hf.1.rpow_const
          (fun _ => Or.inr (by linarith [p.hγ] : 0 ≤ p.γ)))
  have hderivC1 : ContDiff ℝ 1 (deriv (frozenElliptic p f)) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hderivDiff, hsecondCont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hdiff, by simp, hderivC1⟩
end Chemotaxis.Paper1
end
end


