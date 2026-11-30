-- Prove2me | solution 1 for Kyprianou.Ch05.levyZeroGaussianExponentNormSqV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:57:52.958947+00:00
-- url     : https://prove2.me/submissions/59155ba1-565f-4ec4-97b2-28b1c3039636

import Mathlib
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand
import Theorems.hex_52.hex_c8.Thm_ProbabilityTheory_levyCompensatedIntegrand_def
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Squared characteristic exponential from a zero-Gaussian Levy triplet. -/
theorem solution
    (T : LevyKhintchineTriple) (hσ : T.gaussianVariance = 0)
    (t : ℝ≥0) (u : ℝ) :
    ‖Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T u)‖ ^ 2 =
      Real.exp (-2 * (t : ℝ) * (∫ z, 1 - Real.cos (u * z) ∂T.levyMeasure)) := by
  have hi := ProbabilityTheory.integrable_levyCompensatedIntegrand T.levyMeasure_isLevyMeasure u
  have hj (z : ℝ) :
      (ProbabilityTheory.levyCompensatedIntegrand u z).re = Real.cos (u * z) - 1 := by
    rw [ProbabilityTheory.levyCompensatedIntegrand_def]
    by_cases hz : |z| < 1 <;>
      simp [hz, Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, mul_comm]
  have hJ : (∫ z, ProbabilityTheory.levyCompensatedIntegrand u z ∂T.levyMeasure).re =
      ∫ z, Real.cos (u * z) - 1 ∂T.levyMeasure := by
    change RCLike.re (K := ℂ) (∫ z, ProbabilityTheory.levyCompensatedIntegrand u z ∂T.levyMeasure) = _
    rw [← integral_re hi]
    exact integral_congr_ae (Eventually.of_forall hj)
  have hneg : (∫ z, 1 - Real.cos (u * z) ∂T.levyMeasure) =
      -(∫ z, Real.cos (u * z) - 1 ∂T.levyMeasure) := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  have hreal : (Kyprianou.Ch01.levyTripleExponent T u).re =
      -(∫ z, 1 - Real.cos (u * z) ∂T.levyMeasure) := by
    unfold Kyprianou.Ch01.levyTripleExponent
    simp [hσ, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, hJ, hneg]
  rw [Complex.norm_exp, pow_two, ← Real.exp_add]
  congr 1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hreal]
  ring

