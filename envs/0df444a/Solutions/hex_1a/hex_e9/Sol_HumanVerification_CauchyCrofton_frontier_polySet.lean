-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.frontier_polySet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:40:30.755693+00:00
-- url     : https://prove2.me/submissions/7d850e3f-34cd-4032-8bcc-6622b01b18bb

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Theorems.hex_3c.hex_24.Thm_HumanVerification_CauchyCrofton_polySet_subset_halfspace
import Theorems.hex_c6.hex_46.Thm_HumanVerification_CauchyCrofton_polyBody_carrier
import Theorems.hex_da.hex_9c.Thm_HumanVerification_CauchyCrofton_edge_subset_frontier
import Theorems.hex_6a.hex_77.Thm_HumanVerification_CauchyCrofton_exists_angle
import Theorems.hex_f7.hex_25.Thm_HumanVerification_CauchyCrofton_inner_rot
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_90.hex_17.Thm_NRR_Geometry_ConvexBody_frontier_subset
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_ba.hex_60.Thm_NRR_Geometry_ConvexBody_imageLinearIsometryEquiv_carrier
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed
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
theorem _root_.solution (h0 : (0 : Point2) ∈ interior (K : Set Point2)) :
    frontier (polySet K A) = ⋃ j : Fin A.m, edge K A (j : ℤ) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hxP : x ∈ polySet K A :=
      (isCompact_polySet (K := K) (A := A)).isClosed.frontier_subset hx
    have hxnotint : x ∉ interior (polySet K A) := by
      intro hxi
      exact absurd hx (by
        rw [(isCompact_polySet (K := K) (A := A)).isClosed.frontier_eq]
        exact fun h => h.2 hxi)
    have hxne : x ≠ 0 := by
      rintro rfl
      exact hxnotint (zero_mem_interior_polySet h0)
    obtain ⟨t, htmem, hxt⟩ := exists_angle x (A.θ 0)
    obtain ⟨j, hj0, hjm, hj1, hj2⟩ := A.exists_index_mem_range t htmem
    have hc := inner_circleVec_nrm_pos h0 hj1 hj2.le
    have hd := dd_pos h0 (K := K) (A := A) j
    set μ : ℝ := dd K A j / (inner ℝ (circleVec t) (nrm K A j) : ℝ) with hμdef
    have hμpos : 0 < μ := by rw [hμdef]; positivity
    have hray : rayPt K A j t = μ • circleVec t := rfl
    have hraymem : rayPt K A j t ∈ polySet K A :=
      edge_subset_polySet j (rayPt_mem_edge h0 hj1 hj2.le)
    have hxle : ‖x‖ ≤ μ := by
      have hle := polySet_subset_halfspace h0 j hxP
      simp only [Set.mem_ofPred_eq] at hle
      rw [hxt, real_inner_smul_left] at hle
      rw [hμdef, le_div_iff₀ hc]
      exact hle
    have hxeq : ‖x‖ = μ := by
      rcases eq_or_lt_of_le hxle with h | h
      · exact h
      · exfalso
        apply hxnotint
        have : x = (1 - ‖x‖ / μ) • (0 : Point2) + (‖x‖ / μ) • rayPt K A j t := by
          rw [hray, smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ hμpos.ne']
          exact hxt
        rw [this]
        refine Convex.combo_interior_closure_mem_interior convex_polySet
          (zero_mem_interior_polySet h0) (subset_closure hraymem) ?_ (by positivity) (by ring)
        have : ‖x‖ / μ < 1 := (div_lt_one hμpos).2 h
        linarith
    have hxray : x = rayPt K A j t := by
      rw [hray, ← hxeq]; exact hxt
    have hlt : j.toNat < A.m := by omega
    refine Set.mem_iUnion.2 ⟨⟨j.toNat, hlt⟩, ?_⟩
    have hcast : (((⟨j.toNat, hlt⟩ : Fin A.m) : ℤ)) = j := by
      simp [Int.toNat_of_nonneg hj0]
    rw [hcast, hxray]
    exact rayPt_mem_edge h0 hj1 hj2.le
  · exact Set.iUnion_subset fun j => edge_subset_frontier h0 _
end HumanVerification.CauchyCrofton
