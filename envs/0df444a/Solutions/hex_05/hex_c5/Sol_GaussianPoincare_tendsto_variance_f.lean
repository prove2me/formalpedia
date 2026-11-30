-- Prove2me | solution 1 for GaussianPoincare.tendsto_variance_f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:28:29.257479+00:00
-- url     : https://prove2.me/submissions/5c58e36b-30d4-4dce-a92f-50ff5fbf5222

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_54.hex_a8.Thm_GaussianPoincare_tendsto_integral_f
import Theorems.hex_7a.hex_4e.Thm_GaussianPoincare_tendsto_integral_f_sq

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Tendsto (fun n => ∫ x, (f x)^2 ∂(rademacherLaw (n + 1)).toMeasure -
                      (∫ x, f x ∂(rademacherLaw (n + 1)).toMeasure)^2) atTop
      (𝓝 (∫ x, (f x)^2 ∂stdGaussianMeasure - (∫ x, f x ∂stdGaussianMeasure)^2)) := by
  apply Tendsto.sub (tendsto_integral_f_sq hf)
  apply Tendsto.pow
  exact tendsto_integral_f hf
end GaussianPoincare
