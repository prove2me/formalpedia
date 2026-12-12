-- Prove2me | solution 1 for SymBoolFunc.circleIntegral_tsum_zpow
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:04.926892+00:00
-- url     : https://prove2.me/submissions/c0aee77e-3ef2-4f3a-b5fd-ccb4c3484af4

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity

section

namespace SymBoolFunc

open Polynomial Finset

/-- Term-by-term integration of an absolutely convergent Laurent series over a circle. -/
theorem circleIntegral_tsum_zpow__sol {R : ℝ} (hR : 0 < R) {a : ℕ → ℂ} {e : ℕ → ℤ}
    (hs : Summable fun j ↦ ‖a j‖ * R ^ e j) :
    CircleIntegrable (fun z ↦ ∑' j, a j * z ^ e j) 0 R ∧
      (∮ z in C(0, R), ∑' j, a j * z ^ e j) =
        2 * Real.pi * Complex.I * ∑' j, if e j = -1 then a j else 0 := by
  have hnorm : ∀ j θ, ‖a j * (circleMap 0 R θ) ^ e j‖ = ‖a j‖ * R ^ e j := by
    intro j θ
    rw [norm_mul, norm_zpow, norm_circleMap_zero, abs_of_pos hR]
  have hcont : ∀ j, Continuous fun θ ↦ a j * (circleMap 0 R θ) ^ e j := by
    intro j
    exact continuous_const.mul ((continuous_circleMap 0 R).zpow₀ _
      fun θ ↦ Or.inl (circleMap_ne_center hR.ne'))
  have hsumθ : ∀ θ, Summable fun j ↦ a j * (circleMap 0 R θ) ^ e j := fun θ ↦
    Summable.of_norm (by simpa only [hnorm] using hs)
  refine ⟨?_, ?_⟩
  · have : Continuous fun θ ↦ ∑' j, a j * (circleMap 0 R θ) ^ e j :=
      continuous_tsum hcont hs (fun j θ ↦ (hnorm j θ).le)
    exact this.intervalIntegrable _ _
  have hint : ∀ j, (∮ z in C(0, R), a j * z ^ e j) =
      2 * Real.pi * Complex.I * (if e j = -1 then a j else 0) := by
    intro j
    rw [circleIntegral.integral_const_mul]
    split_ifs with he
    · rw [he]
      have := circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0) (R := R)
        (by simpa using hR)
      simp only [sub_zero] at this
      simp only [zpow_neg_one, this]; ring
    · have := circleIntegral.integral_sub_zpow_of_ne he 0 0 R
      simp only [sub_zero] at this
      rw [this]; ring
  have hhas : HasSum (fun j ↦ ∮ z in C(0, R), a j * z ^ e j)
      (∮ z in C(0, R), ∑' j, a j * z ^ e j) := by
    simp only [circleIntegral, deriv_circleMap]
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun j _ ↦ R * (‖a j‖ * R ^ e j)) (fun j ↦ ?_) (fun j ↦ ?_) ?_ ?_ ?_
    · exact (((continuous_circleMap 0 R).mul continuous_const).smul
        (hcont j)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      rw [norm_smul, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hR,
        hnorm]
    · exact Filter.Eventually.of_forall fun θ _ ↦ hs.mul_left R
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun θ _ ↦ (hsumθ θ).hasSum.const_smul _
  rw [← hhas.tsum_eq]
  simp_rw [hint]
  rw [tsum_mul_left]

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.circleIntegral_tsum_zpow__sol := @SymBoolFunc.circleIntegral_tsum_zpow__sol
