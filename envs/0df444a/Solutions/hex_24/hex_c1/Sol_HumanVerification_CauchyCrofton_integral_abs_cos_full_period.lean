-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.integral_abs_cos_full_period
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:52:10.079123+00:00
-- url     : https://prove2.me/submissions/4b72e810-708c-4768-a40a-88d65ebf01be

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
import Theorems.hex_f7.hex_25.Thm_HumanVerification_CauchyCrofton_inner_rot
import Theorems.hex_c6.hex_46.Thm_HumanVerification_CauchyCrofton_polyBody_carrier
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_ba.hex_60.Thm_NRR_Geometry_ConvexBody_imageLinearIsometryEquiv_carrier
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
import Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
import Theorems.hex_1e.hex_b5.Thm_NRR_Geometry_ConvexBody_mem_imageLinearIsometryEquiv
import Theorems.hex_3d.hex_04.Thm_NRR_Geometry_ConvexBody_mem_neg
import Theorems.hex_24.hex_54.Thm_NRR_Geometry_ConvexBody_mem_preimageLinearEquiv
import Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
import Theorems.hex_20.hex_c2.Thm_NRR_Geometry_ConvexBody_neg_carrier
import Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
import Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
import Theorems.hex_58.hex_c1.Thm_NRR_Geometry_ConvexBody_scalePos_one
import Theorems.hex_3f.hex_99.Thm_NRR_Geometry_ConvexBody_supportFunction_neg_body
import Theorems.hex_c7.hex_0b.Thm_NRR_Geometry_ConvexBody_supportFunction_scalePos
import Theorems.hex_b9.hex_cb.Thm_NRR_Geometry_ConvexBody_supportFunction_smul_direction_of_nonneg
import Theorems.hex_60.hex_88.Thm_NRR_Geometry_ConvexBody_supportFunction_translate
import Theorems.hex_61.hex_b9.Thm_NRR_Geometry_ConvexBody_supportFunction_zero_direction
import Theorems.hex_e9.hex_5c.Thm_NRR_Geometry_ConvexBody_toMathlib_carrier
import Theorems.hex_a3.hex_85.Thm_NRR_Geometry_ConvexBody_widthFunction_def
import Theorems.hex_64.hex_2c.Thm_NRR_Geometry_ConvexBody_widthFunction_neg
import Theorems.hex_cc.hex_35.Thm_NRR_Geometry_ConvexBody_widthFunction_scalePos_body
import Theorems.hex_44.hex_25.Thm_NRR_Geometry_ConvexBody_widthFunction_translate
import Theorems.hex_49.hex_5e.Thm_NRR_Geometry_ConvexBody_widthFunction_zero
import Theorems.hex_95.hex_d4.Thm_NRR_Geometry_circleVec_one_coord
import Theorems.hex_4f.hex_5c.Thm_NRR_Geometry_circleVec_zero_coord
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
import Theorems.hex_e0.hex_0c.Thm_NRR_Geometry_planarPerimeter_neg
import Theorems.hex_06.hex_e3.Thm_NRR_Geometry_planarPerimeter_scalePos
import Theorems.hex_60.hex_60.Thm_NRR_Geometry_planarPerimeter_translate
import Theorems.hex_b2.hex_a7.Thm_NRR_Geometry_widthFunction_neg_body
import Theorems.hex_dd.hex_09.Thm_NRR_HumanExport_ConvexFigureModel_carrier_ofBody_apply
import Theorems.hex_28.hex_61.Thm_NRR_HumanExport_ConvexFigureModel_toBody_carrier
import Theorems.hex_a8.hex_8f.Thm_NRR_SolidConvexBody_coe_ofConvexBody
import Theorems.hex_03.hex_01.Thm_NRR_ZeroSum_smul_def
attribute [local simp] HumanVerification.CauchyCrofton.inner_rot
attribute [local simp] HumanVerification.CauchyCrofton.polyBody_carrier
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearIsometryEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearIsometryEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_neg
attribute [local simp] NRR.Geometry.ConvexBody.mem_preimageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.neg_carrier
attribute [local simp] NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_one
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_neg_body
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_smul_direction_of_nonneg
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_zero_direction
attribute [local simp] NRR.Geometry.ConvexBody.toMathlib_carrier
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_def
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_neg
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_scalePos_body
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_zero
attribute [local simp] NRR.Geometry.circleVec_one_coord
attribute [local simp] NRR.Geometry.circleVec_zero_coord
attribute [local simp] NRR.Geometry.norm_circleVec
attribute [local simp] NRR.Geometry.planarPerimeter_neg
attribute [local simp] NRR.Geometry.planarPerimeter_scalePos
attribute [local simp] NRR.Geometry.planarPerimeter_translate
attribute [local simp] NRR.Geometry.widthFunction_neg_body
attribute [local simp] NRR.HumanExport.ConvexFigureModel.carrier_ofBody_apply
attribute [local simp] NRR.HumanExport.ConvexFigureModel.toBody_carrier
attribute [local simp] NRR.SolidConvexBody.coe_ofConvexBody
attribute [local simp] NRR.ZeroSum.smul_def



set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (φ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (θ - φ)|) = 4 := by
  have hpi := Real.pi_pos
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => |Real.cos x|) volume a b :=
    fun a b => (Real.continuous_cos.abs).intervalIntegrable a b
  have h1 : (∫ x in (0 : ℝ)..(Real.pi / 2), |Real.cos x|) = 1 := by
    have hcongr : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), |Real.cos x| = Real.cos x := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩)
    rw [intervalIntegral.integral_congr hcongr, integral_cos]
    simp
  have h2 : (∫ x in (Real.pi / 2 : ℝ)..(3 * Real.pi / 2), |Real.cos x|) = 2 := by
    have hcongr : ∀ x ∈ Set.uIcc (Real.pi / 2 : ℝ) (3 * Real.pi / 2),
        |Real.cos x| = -Real.cos x := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2]))
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
      integral_cos]
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      have : (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 := by ring
      rw [this, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
      ring
    rw [hsin, Real.sin_pi_div_two]
    norm_num
  have h3 : (∫ x in (3 * Real.pi / 2 : ℝ)..(2 * Real.pi), |Real.cos x|) = 1 := by
    have hcongr : ∀ x ∈ Set.uIcc (3 * Real.pi / 2 : ℝ) (2 * Real.pi),
        |Real.cos x| = Real.cos x := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      refine abs_of_nonneg ?_
      have hshift : Real.cos x = Real.cos (x - 2 * Real.pi) := by
        rw [Real.cos_sub_two_pi]
      rw [hshift]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [intervalIntegral.integral_congr hcongr, integral_cos]
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      have : (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 := by ring
      rw [this, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
      ring
    rw [hsin, Real.sin_two_pi]
    norm_num
  have hsplit : (∫ x in (0 : ℝ)..(2 * Real.pi), |Real.cos x|) = 4 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (a := (0:ℝ)) (b := 3 * Real.pi / 2) (c := 2 * Real.pi) (hint _ _) (hint _ _),
      ← intervalIntegral.integral_add_adjacent_intervals
        (a := (0:ℝ)) (b := Real.pi / 2) (c := 3 * Real.pi / 2) (hint _ _) (hint _ _),
      h1, h2, h3]
    norm_num
  have hper2 : Function.Periodic (fun x : ℝ => |Real.cos x|) (2 * Real.pi) := by
    intro x
    show |Real.cos (x + 2 * Real.pi)| = |Real.cos x|
    rw [Real.cos_add_two_pi]
  have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (θ - φ)|)
      = ∫ x in (0 - φ : ℝ)..(2 * Real.pi - φ), |Real.cos x| := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => |Real.cos x|) φ]
  rw [hshift, show (2 * Real.pi - φ : ℝ) = (0 - φ) + 2 * Real.pi by ring,
    hper2.intervalIntegral_add_eq (0 - φ) 0]
  simpa using hsplit
end HumanVerification.CauchyCrofton
