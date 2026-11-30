-- Prove2me | solution 1 for GaussianPoincare.charFun_rademacherMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:23:08.376499+00:00
-- url     : https://prove2.me/submissions/68dd664b-d2e4-459f-a61f-07cc0859ac31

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
theorem _root_.solution (t : ℝ) : charFun rademacherMeasure t = Real.cos t := by
  simp only [rademacherMeasure, charFun_apply_real]
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure]
  · rw [integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div, ofReal_neg,
      ofReal_one, neg_mul, mul_neg, mul_one]
    -- Goal: 2⁻¹ • exp(-it) + 2⁻¹ • exp(it) = cos(t) where 2⁻¹ : ℝ
    calc
      (2 : ℝ)⁻¹ • Complex.exp (-(↑t * I)) + (2 : ℝ)⁻¹ • Complex.exp (↑t * I)
          = Complex.ofReal ((2 : ℝ)⁻¹) * Complex.exp (-(↑t * I)) +
              Complex.ofReal ((2 : ℝ)⁻¹) * Complex.exp (↑t * I) := by
            exact congrArg₂ (fun x y : ℂ => x + y)
              (RCLike.real_smul_eq_coe_mul ((2 : ℝ)⁻¹) (Complex.exp (-(↑t * I))))
              (RCLike.real_smul_eq_coe_mul ((2 : ℝ)⁻¹) (Complex.exp (↑t * I)))
      _ = ↑(Real.cos t) := by
        rw [add_comm, ← mul_add]
        -- Use Complex.two_cos: 2 * cos x = exp(x*I) + exp(-x*I)
        rw [ofReal_inv]
        have h := Complex.two_cos (↑t)
        rw [neg_mul] at h
        rw [← h]
        simp only [ofReal_ofNat]
        rw [show ((2 : ℂ))⁻¹ * ((2 : ℂ) * Complex.cos ↑t) = Complex.cos ↑t by field_simp]
        exact (Complex.ofReal_cos t).symm
  · exact Integrable.smul_measure (integrable_dirac (by simp : ‖_‖ₑ < ⊤)) (by simp)
  · exact Integrable.smul_measure (integrable_dirac (by simp : ‖_‖ₑ < ⊤)) (by simp)
end GaussianPoincare
