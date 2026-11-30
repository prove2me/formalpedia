-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.mem_normGroup_iff_of_reciprocity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:58:54.928322+00:00
-- url     : https://prove2.me/submissions/0a6767cf-99f9-4561-941f-0aa6f6c4f4e2

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Theorems.hex_ab.hex_22.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_mk_eq_one_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
open GroundTheory.LocalField.Abstract.ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
  (D : ClassFieldData G A) (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]
variable {K L : OpenSubgroup G}
namespace GroundTheory.LocalField.Abstract.ClassFieldData
theorem _root_.solution (hL : IsAbelianExtension K L)
    [((L : Subgroup G).subgroupOf K).Normal] {x : (K : Subgroup G)}
    {a : fixedModule A (K : Subgroup G)}
    (h : D.reciprocity hL.le hax (x : (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) =
      (a : tateZero A (K : Subgroup G) (L : Subgroup G))) :
    a ∈ normGroup A K L ↔ (x : G) ∈ (L : Subgroup G) := by
  rw [← D.reciprocity_mk_eq_one_iff hax hL, h, QuotientGroup.eq_one_iff]
  rfl
end GroundTheory.LocalField.Abstract.ClassFieldData
