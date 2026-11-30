-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.edge_inter_subset_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:32:02.1357+00:00
-- url     : https://prove2.me/submissions/3cadd345-d881-42ae-96c9-e5049ca04b63

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Theorems.hex_c6.hex_46.Thm_HumanVerification_CauchyCrofton_polyBody_carrier
import Theorems.hex_e7.hex_32.Thm_HumanVerification_CauchyCrofton_ne_zero_of_mem_edge
import Theorems.hex_b9.hex_2f.Thm_HumanVerification_CauchyCrofton_exists_angle_of_mem_edge
import Theorems.hex_be.hex_89.Thm_HumanVerification_CauchyCrofton_eq_vtx_left_of_mem_edge
import Theorems.hex_2d.hex_35.Thm_HumanVerification_CauchyCrofton_eq_vtx_right_of_mem_edge
import Theorems.hex_11.hex_a4.Thm_HumanVerification_CauchyCrofton_circleVec_eq_iff_exists
import Theorems.hex_f7.hex_25.Thm_HumanVerification_CauchyCrofton_inner_rot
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


attribute [local simp] HumanVerification.CauchyCrofton.polyBody_carrier

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {j k : ℤ} (hj0 : 0 ≤ j) (hjm : j < A.m) (hk0 : 0 ≤ k) (hkm : k < A.m) (hjk : j ≠ k) :
    edge K A j ∩ edge K A k ⊆ {vtx K A j, vtx K A (j + 1)} := by
  rintro x ⟨hxj, hxk⟩
  have hxne : x ≠ 0 := ne_zero_of_mem_edge h0 hxj
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hxne
  obtain ⟨t, ht1, ht2, hxt⟩ := exists_angle_of_mem_edge h0 hxj
  obtain ⟨u, hu1, hu2, hxu⟩ := exists_angle_of_mem_edge h0 hxk
  have hcirc : circleVec t = circleVec u := by
    have : ‖x‖ • circleVec t = ‖x‖ • circleVec u := by rw [← hxt, ← hxu]
    exact smul_right_injective _ hxpos.ne' this
  obtain ⟨q, hq⟩ := circleVec_eq_iff_exists hcirc
  have hθm : A.θ (A.m : ℤ) = A.θ 0 + 2 * Real.pi := by
    have := A.period 0
    simpa using this
  have hlow_t : A.θ 0 ≤ t := le_trans (A.strictMono.monotone hj0) ht1
  have hhigh_t : t ≤ A.θ 0 + 2 * Real.pi := by
    rw [← hθm]
    exact le_trans ht2 (A.strictMono.monotone (by omega))
  have hlow_u : A.θ 0 ≤ u := le_trans (A.strictMono.monotone hk0) hu1
  have hhigh_u : u ≤ A.θ 0 + 2 * Real.pi := by
    rw [← hθm]
    exact le_trans hu2 (A.strictMono.monotone (by omega))
  have hpi := Real.pi_pos
  have hqbound : q = 0 ∨ q = 1 ∨ q = -1 := by
    have h1 : (q : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi := by linarith
    have h2 : -(2 * Real.pi) ≤ (q : ℝ) * (2 * Real.pi) := by linarith
    have hq1 : (q : ℝ) ≤ 1 := by nlinarith
    have hq2 : (-1 : ℝ) ≤ (q : ℝ) := by nlinarith
    have : q ≤ 1 := by exact_mod_cast hq1
    have : -1 ≤ q := by exact_mod_cast hq2
    omega
  rcases hqbound with rfl | rfl | rfl
  · -- same angle
    simp only [Int.cast_zero, zero_mul, add_zero] at hq
    rw [hq] at hu1 hu2
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · have hmono : A.θ (j + 1) ≤ A.θ k := A.strictMono.monotone (by omega)
      have htj : t = A.θ (j + 1) := le_antisymm ht2 (le_trans hmono hu1)
      right
      exact eq_vtx_right_of_mem_edge h0 hxj (by rw [← htj]; exact hxt)
    · have hmono : A.θ (k + 1) ≤ A.θ j := A.strictMono.monotone (by omega)
      have htj : t = A.θ j := le_antisymm (le_trans hu2 hmono) ht1
      left
      exact eq_vtx_left_of_mem_edge h0 hxj (by rw [← htj]; exact hxt)
  · -- `u = t + 2π`
    simp only [Int.cast_one, one_mul] at hq
    have htlow : t = A.θ 0 := le_antisymm (by linarith) hlow_t
    have hjzero : A.θ j = A.θ 0 := le_antisymm (by rw [← htlow]; exact ht1)
      (A.strictMono.monotone hj0)
    left
    exact eq_vtx_left_of_mem_edge h0 hxj (by rw [hjzero, ← htlow]; exact hxt)
  · -- `u = t - 2π`
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hq
    have hthigh : t = A.θ 0 + 2 * Real.pi := le_antisymm hhigh_t (by linarith)
    have hjm1 : A.θ (j + 1) = A.θ 0 + 2 * Real.pi := by
      refine le_antisymm ?_ (by rw [← hthigh]; exact ht2)
      rw [← hθm]
      exact A.strictMono.monotone (by omega)
    right
    exact eq_vtx_right_of_mem_edge h0 hxj (by rw [hjm1, ← hthigh]; exact hxt)
end HumanVerification.CauchyCrofton
