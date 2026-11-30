-- Prove2me | solution 1 for NRR.BodySpace.mem_limit_of_tendsto_nonemptyCompacts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:06:04.602714+00:00
-- url     : https://prove2.me/submissions/8ccace9a-653a-4bec-ada8-02d6fd82e14e

import Mathlib
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
import Theorems.hex_63.hex_47.Thm_NRR_ConvexSubbody_body_carrier
import Theorems.hex_8c.hex_c7.Thm_NRR_ConvexSubbody_coe_to_set
import Theorems.hex_e3.hex_a7.Thm_NRR_ConvexSubbody_isCompact
import Theorems.hex_11.hex_36.Thm_NRR_ConvexSubbody_toNonemptyCompacts_carrier
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
import Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
import Theorems.hex_24.hex_54.Thm_NRR_Geometry_ConvexBody_mem_preimageLinearEquiv
import Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
import Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
import Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
import Theorems.hex_58.hex_c1.Thm_NRR_Geometry_ConvexBody_scalePos_one
import Theorems.hex_c7.hex_0b.Thm_NRR_Geometry_ConvexBody_supportFunction_scalePos
import Theorems.hex_b9.hex_cb.Thm_NRR_Geometry_ConvexBody_supportFunction_smul_direction_of_nonneg
import Theorems.hex_60.hex_88.Thm_NRR_Geometry_ConvexBody_supportFunction_translate
import Theorems.hex_61.hex_b9.Thm_NRR_Geometry_ConvexBody_supportFunction_zero_direction
import Theorems.hex_e9.hex_5c.Thm_NRR_Geometry_ConvexBody_toMathlib_carrier
import Theorems.hex_a3.hex_85.Thm_NRR_Geometry_ConvexBody_widthFunction_def
import Theorems.hex_64.hex_2c.Thm_NRR_Geometry_ConvexBody_widthFunction_neg
import Theorems.hex_49.hex_5e.Thm_NRR_Geometry_ConvexBody_widthFunction_zero
import Theorems.hex_95.hex_d4.Thm_NRR_Geometry_circleVec_one_coord
import Theorems.hex_4f.hex_5c.Thm_NRR_Geometry_circleVec_zero_coord
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
import Theorems.hex_a8.hex_8f.Thm_NRR_SolidConvexBody_coe_ofConvexBody
attribute [local simp] NRR.ConvexSubbody.body_carrier
attribute [local simp] NRR.ConvexSubbody.coe_to_set
attribute [local simp] NRR.ConvexSubbody.toNonemptyCompacts_carrier
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_preimageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_one
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_smul_direction_of_nonneg
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_zero_direction
attribute [local simp] NRR.Geometry.ConvexBody.toMathlib_carrier
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_def
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_neg
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_zero
attribute [local simp] NRR.Geometry.circleVec_one_coord
attribute [local simp] NRR.Geometry.circleVec_zero_coord
attribute [local simp] NRR.Geometry.norm_circleVec
attribute [local simp] NRR.SolidConvexBody.coe_ofConvexBody


section
open MeasureTheory Metric Filter Topology EMetric
open NRR.Geometry
namespace NRR
namespace BodySpace
variable {C : ℕ → TopologicalSpace.NonemptyCompacts Plane}
variable {C₀ : TopologicalSpace.NonemptyCompacts Plane}
private theorem nonemptyCompacts_edist_eq
    (s t : TopologicalSpace.NonemptyCompacts Plane) :
    edist s t = Metric.hausdorffEDist (s : Set Plane) (t : Set Plane) :=
  (TopologicalSpace.NonemptyCompacts.isometry_toCloseds s t).symm.trans
    TopologicalSpace.Closeds.edist_eq
end BodySpace
end NRR
end

set_option autoImplicit true
open MeasureTheory Metric Filter Topology EMetric
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {C : ℕ → TopologicalSpace.NonemptyCompacts Plane}
variable {C₀ : TopologicalSpace.NonemptyCompacts Plane}
namespace NRR.BodySpace
theorem _root_.solution
    {x : ℕ → Plane} {x₀ : Plane}
    (hC : Tendsto C atTop (𝓝 C₀))
    (hx : Tendsto x atTop (𝓝 x₀))
    (hmem : ∀ m, x m ∈ (C m : Set Plane)) :
    x₀ ∈ (C₀ : Set Plane) := by
  have hclosed : IsClosed (C₀ : Set Plane) := C₀.isCompact.isClosed
  rw [Metric.mem_iff_infEDist_zero_of_closed hclosed]
  -- The Hausdorff extended distances tend to zero.
  have hHaus : Tendsto (fun m => Metric.hausdorffEDist (C m : Set Plane) (C₀ : Set Plane))
      atTop (𝓝 0) := by
    have hCe : Tendsto (fun m => edist (C m) C₀) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      filter_upwards [(EMetric.tendsto_nhds).1 hC ε hε] with m hm using hm.le
    exact hCe.congr fun m => nonemptyCompacts_edist_eq (C m) C₀
  -- The point distances tend to zero.
  have hxe : Tendsto (fun m => edist x₀ (x m)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [(EMetric.tendsto_nhds).1 hx ε hε] with m hm
    rw [edist_comm]; exact hm.le
  -- `infEDist x₀ C₀` is dominated by a null sequence, hence zero.
  have hbound : ∀ m, infEDist x₀ (C₀ : Set Plane) ≤
      Metric.hausdorffEDist (C m : Set Plane) (C₀ : Set Plane) + edist x₀ (x m) := by
    intro m
    calc infEDist x₀ (C₀ : Set Plane)
          ≤ infEDist (x m) (C₀ : Set Plane) + edist x₀ (x m) :=
            infEDist_le_infEDist_add_edist
      _ ≤ Metric.hausdorffEDist (C m : Set Plane) (C₀ : Set Plane) + edist x₀ (x m) := by
            gcongr
            exact infEDist_le_hausdorffEDist_of_mem (hmem m)
  have hsum : Tendsto
      (fun m => Metric.hausdorffEDist (C m : Set Plane) (C₀ : Set Plane) + edist x₀ (x m))
      atTop (𝓝 0) := by simpa using hHaus.add hxe
  have hle := le_of_tendsto_of_tendsto tendsto_const_nhds hsum
    (Filter.Eventually.of_forall hbound)
  exact nonpos_iff_eq_zero.mp hle
end NRR.BodySpace
