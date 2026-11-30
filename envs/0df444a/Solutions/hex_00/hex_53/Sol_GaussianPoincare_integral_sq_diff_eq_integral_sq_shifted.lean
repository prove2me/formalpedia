-- Prove2me | solution 1 for GaussianPoincare.integral_sq_diff_eq_integral_sq_shifted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:26:28.831539+00:00
-- url     : https://prove2.me/submissions/e603409f-d9d6-4070-9813-96530a77e99e

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_f3.hex_89.Thm_GaussianPoincare_sq_aPlusMinus_eq_sq_shifted_ae

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution (n : ℕ) [NeZero n] (f : ℝ → ℝ) :
    ∫ x, (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2 ∂(rademacherProductMeasure n) =
    ∫ x, (f (rademacherSumProd n x) - f (rademacherSumShifted n 0 x))^2
      ∂(rademacherProductMeasure n) := by
  apply integral_congr_ae
  exact sq_aPlusMinus_eq_sq_shifted_ae n
end GaussianPoincare
