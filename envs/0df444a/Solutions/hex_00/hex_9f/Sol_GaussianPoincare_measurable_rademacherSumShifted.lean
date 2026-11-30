-- Prove2me | solution 1 for GaussianPoincare.measurable_rademacherSumShifted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:13:41.208599+00:00
-- url     : https://prove2.me/submissions/4c573a26-5f24-4a3c-a0b5-465f74c71578

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_76.hex_4c.Thm_EfronSteinApp_measurable_rademacherSumProd


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution (n : ℕ) [NeZero n] (i : Fin n) :
    Measurable (rademacherSumShifted n i) := by
  unfold rademacherSumShifted
  apply Measurable.sub (measurable_rademacherSumProd n)
  apply Measurable.div (Measurable.const_mul (measurable_pi_apply i) 2) measurable_const
end GaussianPoincare
