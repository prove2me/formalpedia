-- Prove2me | Definitions.hex_ad.hex_d1.Def_NRR_PrimeRefinement_IndexedPartition
-- name    : NRR_PrimeRefinement_IndexedPartition
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:10:45.064453+00:00
-- url     : https://prove2.me/theorems/add1d529-da01-550b-92bb-74ab5c0dbbd6
-- title:
--   Indexed Partition
-- statement:
--   Definitions and structural lemmas for Indexed Partition, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/IndexedPartition.lean

import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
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
import Theorems.hex_a8.hex_8f.Thm_NRR_SolidConvexBody_coe_ofConvexBody
import Theorems.hex_03.hex_01.Thm_NRR_ZeroSum_smul_def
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
attribute [local simp] NRR.SolidConvexBody.coe_ofConvexBody
attribute [local simp] NRR.ZeroSum.smul_def


set_option autoImplicit true
open MeasureTheory
namespace NRR
structure IndexedConvexPartition (K : Body) (ι : Type*) where
  piece : ι → Body
  subset : ∀ i, (piece i : Set E2) ⊆ (K : Set E2)
  covers : (K : Set E2) ⊆ ⋃ i, (piece i : Set E2)
  nullOverlap :
    ∀ i j, i ≠ j →
      volume ((piece i : Set E2) ∩ (piece j : Set E2)) = 0
namespace IndexedConvexPartition
variable {K L : Body} {ι κ : Type*}
def IsEqualArea (P : IndexedConvexPartition K ι) : Prop :=
  ∀ i j, (P.piece i).area = (P.piece j).area
def HasEqualPerimeter (P : IndexedConvexPartition K ι) : Prop :=
  ∀ i j, (P.piece i).perimeter = (P.piece j).perimeter
def ofConvexPartition {n : ℕ} (P : ConvexPartition K n) :
    IndexedConvexPartition K (Fin n) where
  piece := P.piece
  subset := P.subset
  covers := P.covers
  nullOverlap := P.nullOverlap
noncomputable def singleton (K : Body) : IndexedConvexPartition K Unit where
  piece := fun _ => K
  subset := fun _ => subset_rfl
  covers := Set.subset_iUnion_of_subset () subset_rfl
  nullOverlap := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
def castBody (h : K = L) (P : IndexedConvexPartition K ι) :
    IndexedConvexPartition L ι :=
  h ▸ P
def reindex (P : IndexedConvexPartition K ι) (e : κ ≃ ι) :
    IndexedConvexPartition K κ where
  piece i := P.piece (e i)
  subset i := P.subset (e i)
  covers := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (P.covers hx)
    exact Set.mem_iUnion.mpr ⟨e.symm i, by simpa using hi⟩
  nullOverlap := by
    intro i j hij
    exact P.nullOverlap (e i) (e j) (fun h => hij (e.injective h))
noncomputable def toConvexPartition
    [Fintype ι] (P : IndexedConvexPartition K ι) :
    ConvexPartition K (Fintype.card ι) :=
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  { piece := fun i => P.piece (e i)
    subset := fun i => P.subset (e i)
    covers := by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (P.covers hx)
      exact Set.mem_iUnion.mpr ⟨e.symm i, by simpa using hi⟩
    nullOverlap := by
      intro i j hij
      exact P.nullOverlap (e i) (e j) (fun h => hij (e.injective h)) }
end IndexedConvexPartition
end NRR


