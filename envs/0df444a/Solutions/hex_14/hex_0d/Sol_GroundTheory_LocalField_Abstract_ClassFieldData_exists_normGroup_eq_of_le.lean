-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.exists_normGroup_eq_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:19:20.999931+00:00
-- url     : https://prove2.me/submissions/bc0ccf3a-ed4c-43c2-8f53-14e118e188b6

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Theorems.hex_e1.hex_03.Thm_GroundTheory_LocalField_Abstract_le_maxAbelian
import Theorems.hex_e7.hex_b4.Thm_GroundTheory_LocalField_Abstract_isAbelianExtension_maxAbelian
import Theorems.hex_ec.hex_82.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_normGroup_maxAbelian
import Theorems.hex_4c.hex_3d.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_exists_normGroup_eq_of_le_of_isAbelianExtension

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
variable {K L L' : OpenSubgroup G}
include D hax
namespace GroundTheory.LocalField.Abstract.ClassFieldData
theorem _root_.solution (hLK : L ≤ K) {B : Subgroup (fixedModule A (K : Subgroup G))}
    (hB : normGroup A K L ≤ B) :
    ∃ H : OpenSubgroup G, IsAbelianExtension K H ∧ L ≤ H ∧ normGroup A K H = B := by
  rw [← D.normGroup_maxAbelian hax hLK] at hB
  obtain ⟨H, hH, hMH, e⟩ :=
    D.exists_normGroup_eq_of_le_of_isAbelianExtension hax (isAbelianExtension_maxAbelian hLK) hB
  exact ⟨H, hH, (le_maxAbelian hLK).trans hMH, e⟩
end GroundTheory.LocalField.Abstract.ClassFieldData
