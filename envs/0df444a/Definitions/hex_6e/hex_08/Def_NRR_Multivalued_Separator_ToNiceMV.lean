-- Prove2me | Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV
-- name    : NRR_Multivalued_Separator_ToNiceMV
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:03:01.932138+00:00
-- url     : https://prove2.me/theorems/6e0825c1-5fd1-5002-832c-6c3eb3a034b8
-- title:
--   To Nice MV
-- statement:
--   Definitions and structural lemmas for To Nice MV, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/ToNiceMV.lean

import Definitions.hex_3d.hex_e6.Def_NRR_Multivalued_Separator_SignedDistance
import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Theorems.hex_90.hex_20.Thm_NRR_TopBottomSeparator_signedDistance_left_neg
import Theorems.hex_72.hex_7b.Thm_NRR_TopBottomSeparator_signedDistance_right_pos

set_option autoImplicit true
namespace NRR
namespace TopBottomSeparator
section ToNiceMV
variable {X : Type*} [MetricSpace X] [Nonempty X]
noncomputable def toNiceMV
    (S : TopBottomSeparator X) :
    NiceMV X where
  evalMap := S.signedDistanceMap
  left_neg := S.signedDistance_left_neg
  right_pos := S.signedDistance_right_pos
end ToNiceMV
section Pullback
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
def pullback
    (S : TopBottomSeparator X) (f : C(Y, X)) :
    TopBottomSeparator Y where
  carrier := (fun z : Y × SignedInterval => (f z.1, z.2)) ⁻¹' S.carrier
  isClosed_carrier :=
    S.isClosed_carrier.preimage ((f.continuous.comp continuous_fst).prodMk continuous_snd)
  lower := (fun z : Y × SignedInterval => (f z.1, z.2)) ⁻¹' S.lower
  upper := (fun z : Y × SignedInterval => (f z.1, z.2)) ⁻¹' S.upper
  isOpen_lower :=
    S.isOpen_lower.preimage ((f.continuous.comp continuous_fst).prodMk continuous_snd)
  isOpen_upper :=
    S.isOpen_upper.preimage ((f.continuous.comp continuous_fst).prodMk continuous_snd)
  disjoint_lower_upper := S.disjoint_lower_upper.preimage _
  compl_eq := by
    rw [← Set.preimage_compl, S.compl_eq, Set.preimage_union]
  bottom_subset_lower := fun z hz => S.bottom_subset_lower hz
  top_subset_upper := fun z hz => S.top_subset_upper hz
end Pullback
end TopBottomSeparator
end NRR


