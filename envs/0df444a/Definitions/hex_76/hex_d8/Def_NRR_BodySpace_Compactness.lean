-- Prove2me | Definitions.hex_76.hex_d8.Def_NRR_BodySpace_Compactness
-- name    : NRR_BodySpace_Compactness
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T22:32:02.348424+00:00
-- url     : https://prove2.me/theorems/76d828ae-239d-507e-be83-1ab3b66cc2f5
-- title:
--   Compactness
-- statement:
--   Definitions and structural lemmas for Compactness, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Compactness.lean

import Mathlib
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
import Theorems.hex_ce.hex_d2.Thm_NRR_BodySpace_isClosed_convex_nonemptyCompacts
import Theorems.hex_63.hex_47.Thm_NRR_ConvexSubbody_body_carrier
import Theorems.hex_8c.hex_c7.Thm_NRR_ConvexSubbody_coe_to_set
import Theorems.hex_85.hex_d9.Thm_NRR_ConvexSubbody_convex
import Theorems.hex_3b.hex_50.Thm_NRR_ConvexSubbody_embedding_toNonemptyCompacts
import Theorems.hex_d1.hex_71.Thm_NRR_ConvexSubbody_ext
import Theorems.hex_e3.hex_a7.Thm_NRR_ConvexSubbody_isCompact
import Theorems.hex_f1.hex_db.Thm_NRR_ConvexSubbody_subset_parent
import Theorems.hex_11.hex_36.Thm_NRR_ConvexSubbody_toNonemptyCompacts_carrier
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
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
attribute [local ext] NRR.ConvexSubbody.ext
attribute [local ext] NRR.Geometry.ConvexBody.ext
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


set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
namespace NRR
def convexSubbodyLocus (K : Geometry.ConvexBody Plane) :
    Set (TopologicalSpace.NonemptyCompacts Plane) :=
  {C | (C : Set Plane) ⊆ (K : Set Plane) ∧ Convex ℝ (C : Set Plane)}
theorem isCompact_convexSubbodyLocus (K : Geometry.ConvexBody Plane) :
    IsCompact (convexSubbodyLocus K) := by
  have hlocus : convexSubbodyLocus K =
      {L : TopologicalSpace.NonemptyCompacts Plane | (L : Set Plane) ⊆ (K : Set Plane)}
        ∩ {C : TopologicalSpace.NonemptyCompacts Plane | Convex ℝ (C : Set Plane)} := by
    ext L; simp [convexSubbodyLocus, Set.mem_inter_iff]
  rw [hlocus]
  exact (TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isCompact K.isCompact).inter_right
    BodySpace.isClosed_convex_nonemptyCompacts
namespace ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
theorem range_toNonemptyCompacts (K : Geometry.ConvexBody Plane) :
    Set.range (ConvexSubbody.toNonemptyCompacts (K := K)) = convexSubbodyLocus K := by
  ext L
  constructor
  · rintro ⟨C, rfl⟩
    exact ⟨C.subset_parent, C.convex⟩
  · rintro ⟨hsub, hconv⟩
    exact ⟨⟨⟨(L : Set Plane), hconv, L.isCompact', L.nonempty'⟩, hsub⟩,
      TopologicalSpace.NonemptyCompacts.ext rfl⟩
theorem isCompact_univ (K : Geometry.ConvexBody Plane) :
    IsCompact (Set.univ : Set (ConvexSubbody K)) := by
  rw [ConvexSubbody.embedding_toNonemptyCompacts.isCompact_iff, Set.image_univ,
    ConvexSubbody.range_toNonemptyCompacts]
  exact isCompact_convexSubbodyLocus K
noncomputable instance instCompactSpace : CompactSpace (ConvexSubbody K) :=
  ⟨ConvexSubbody.isCompact_univ K⟩
end ConvexSubbody
end NRR


