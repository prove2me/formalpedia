-- Prove2me | solution 1 for GaussianPoincare.integral_n_sq_diff_eq_four_sq_rescaledDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:24:05.466167+00:00
-- url     : https://prove2.me/submissions/a16347b7-4cb7-4787-8a4f-e377c5162d4b

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution {f : ℝ → ℝ} (_ : CompactlySupportedSmooth f)
    (n : ℕ) [NeZero n] :
    (n : ℝ) * ∫ x, (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2 ∂rademacherProductMeasure n =
    4 * ∫ x, (rescaledDiff n f x)^2 ∂rademacherProductMeasure n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt_sq : (Real.sqrt n)^2 = n := Real.sq_sqrt (le_of_lt hn_pos)
  -- rescaledDiff² = (√n/2)² * (f(a⁺)-f(a⁻))² = (n/4) * (f(a⁺)-f(a⁻))²
  have heq_pointwise : ∀ x, (rescaledDiff n f x)^2 =
      (n : ℝ) / 4 * (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2 := by
    intro x
    simp only [rescaledDiff, mul_pow, div_pow]
    rw [hsqrt_sq]
    ring
  simp_rw [heq_pointwise, MeasureTheory.integral_const_mul]
  ring
end GaussianPoincare
