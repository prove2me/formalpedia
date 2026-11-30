-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.exists_supporting_direction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:51:17.451193+00:00
-- url     : https://prove2.me/submissions/01346cc6-2c6a-42d1-967a-e7e98389d885

import Definitions.hex_e3.hex_e5.Def_HumanVerification_CauchyCrofton_NearestProjection
import Definitions.hex_ae.hex_1c.Def_HumanVerification_CauchyCrofton_HausdorffMonotonicity
import Theorems.hex_36.hex_34.Thm_HumanVerification_CauchyCrofton_nearestPoint_eq_self
import Theorems.hex_92.hex_4c.Thm_HumanVerification_CauchyCrofton_nearestPoint_mem
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_ba.hex_60.Thm_NRR_Geometry_ConvexBody_imageLinearIsometryEquiv_carrier
import Theorems.hex_83.hex_5a.Thm_NRR_Geometry_ConvexBody_interior_nonempty
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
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
attribute [local simp] HumanVerification.CauchyCrofton.nearestPoint_eq_self
attribute [local simp] HumanVerification.CauchyCrofton.nearestPoint_mem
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
open Set MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (K : Body) {x : Point2} (hx : x ∈ frontier (K : Set Point2)) :
    ∃ n : Point2, n ≠ 0 ∧ ∀ y ∈ (K : Set Point2), (inner ℝ y n : ℝ) ≤ (inner ℝ x n : ℝ) := by
  have hxnot : x ∉ interior (K : Set Point2) := by
    rw [K.isCompact.isClosed.frontier_eq] at hx
    exact hx.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (s := interior (K : Set Point2))
    (K.convex.interior) isOpen_interior hxnot
  set n : Point2 := (InnerProductSpace.toDual ℝ Point2).symm f with hn
  have hfe : (InnerProductSpace.toDual ℝ Point2) n = f := by
    rw [hn, LinearIsometryEquiv.apply_symm_apply]
  have hfn : ∀ y : Point2, f y = (inner ℝ y n : ℝ) := by
    intro y
    rw [← hfe, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  obtain ⟨z, hz⟩ := K.interior_nonempty
  refine ⟨n, ?_, ?_⟩
  · intro hn0
    have hlt := hf z hz
    rw [hfn, hfn, hn0] at hlt
    simp at hlt
  · intro y hy
    by_contra hcon
    push Not at hcon
    have hfz : (inner ℝ z n : ℝ) < (inner ℝ x n : ℝ) := by
      have := hf z hz
      rwa [hfn, hfn] at this
    set fz : ℝ := (inner ℝ z n : ℝ)
    set fx : ℝ := (inner ℝ x n : ℝ)
    set fy : ℝ := (inner ℝ y n : ℝ)
    have hzy : fz < fy := lt_trans hfz hcon
    set τ : ℝ := (fx - fz) / (fy - fz) with hτ
    have hτlt : τ < 1 := by
      rw [hτ, div_lt_one (by linarith)]
      linarith
    set t : ℝ := (max τ 0 + 1) / 2 with ht
    have htτ : τ < t := by
      rw [ht]
      have h1 : τ ≤ max τ 0 := le_max_left _ _
      have h2 : max τ 0 < 1 := max_lt hτlt one_pos
      linarith
    have ht0 : 0 ≤ t := by
      rw [ht]
      have : (0:ℝ) ≤ max τ 0 := le_max_right _ _
      linarith
    have ht1 : t < 1 := by
      rw [ht]
      have : max τ 0 < 1 := max_lt hτlt one_pos
      linarith
    have hmem : (1 - t) • z + t • y ∈ interior (K : Set Point2) :=
      K.convex.combo_interior_closure_mem_interior hz (subset_closure hy)
        (by linarith) ht0 (by ring)
    have hlt := hf _ hmem
    simp only [hfn] at hlt
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hlt
    have hgt : fx < (1 - t) * fz + t * fy := by
      rw [hτ, div_lt_iff₀ (by linarith)] at htτ
      nlinarith
    linarith
end HumanVerification.CauchyCrofton
