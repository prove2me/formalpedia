-- Prove2me | solution 1 for GaussianPoincare.sq_aPlusMinus_eq_sq_shifted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:24:32.40967+00:00
-- url     : https://prove2.me/submissions/ace8eb31-37e7-44bf-b1e6-9d02320a7545

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_c4.hex_a2.Thm_GaussianPoincare_aPlusProd_aMinusProd_eq_when_eps_pos

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution (n : ℕ) [NeZero n] {f : ℝ → ℝ} (x : RademacherSpace n)
    (hx : x 0 = 1 ∨ x 0 = -1) :
    (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2 =
    (f (rademacherSumProd n x) - f (rademacherSumShifted n 0 x))^2 := by
  rcases hx with hpos | hneg
  · -- Case εᵢ = 1: a⁺ = Sₙ, a⁻ = shifted
    obtain ⟨haplus, haminus⟩ := aPlusProd_aMinusProd_eq_when_eps_pos n x hpos
    rw [haplus, haminus]
  · -- Case εᵢ = -1: a⁺ = shifted + offset, a⁻ = Sₙ
    -- We have a⁺ - a⁻ = 2/√n (constant), so a⁺ = Sₙ + 2/√n, a⁻ = Sₙ
    -- shifted = Sₙ - 2*(-1)/√n = Sₙ + 2/√n = a⁺
    have hshifted_eq_aplus : rademacherSumShifted n 0 x = aPlusProd n 0 x := by
      unfold rademacherSumShifted aPlusProd
      simp [hneg]; ring
    have haminus_eq_sum : aMinusProd n 0 x = rademacherSumProd n x := by
      unfold aMinusProd; simp [hneg]
    rw [hshifted_eq_aplus, haminus_eq_sum]
    ring
end GaussianPoincare
