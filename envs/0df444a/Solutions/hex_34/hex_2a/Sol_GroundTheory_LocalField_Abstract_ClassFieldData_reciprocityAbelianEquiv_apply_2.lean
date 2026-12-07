-- Prove2me | solution 2 for GroundTheory.LocalField.Abstract.ClassFieldData.reciprocityAbelianEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:11:04.306062+00:00
-- url     : https://prove2.me/submissions/823e2fda-5c91-49aa-a4bd-c3883695f749

import Mathlib
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Definitions.hex_8f.hex_ff.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityAbelianizationRestrictReciprocityLimi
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
theorem solution (hL : IsAbelianExtension K L) [((L : Subgroup G).subgroupOf K).Normal]
    (q : (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) :
    D.reciprocityAbelianEquiv hax hL q = D.reciprocity hL.le hax q := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
