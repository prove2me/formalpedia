-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedAddHaar.isCompact_setOf_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:13:27.307077+00:00
-- url     : https://prove2.me/submissions/adf7f228-5a7a-474a-8498-73c66b3b5e16

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Theorems.hex_83.hex_9c.Thm_GroundTheory_Automorphic_RestrictedAddHaar_isCompact_box_inter_preimage
import Theorems.hex_6c.hex_59.Thm_GroundTheory_Automorphic_RestrictedAddHaar_setOf_forall_mem_eq
import Theorems.hex_eb.hex_35.Thm_GroundTheory_Automorphic_RestrictedHaar_isCompact_box_inter_preimage
import Theorems.hex_69.hex_4d.Thm_GroundTheory_Automorphic_RestrictedHaar_setOf_forall_mem_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RestrictedAddHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, AddGroup (G i)] (C : ∀ i, AddSubgroup (G i))
variable [∀ i, TopologicalSpace (G i)]
variable [∀ i, IsTopologicalAddGroup (G i)] [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [MeasurableSpace (Πʳ i, [G i, (C i : Set (G i))])] [BorelSpace (Πʳ i, [G i, (C i : Set (G i))])]
namespace GroundTheory.Automorphic.RestrictedAddHaar
theorem _root_.solution (hCo : ∀ i, IsOpen (C i : Set (G i)))
    (hCc : ∀ i, IsCompact (C i : Set (G i))) :
    IsCompact {x : Πʳ i, [G i, (C i : Set (G i))] | ∀ i, x i ∈ C i} := by
  rw [setOf_forall_mem_eq]
  refine isCompact_box_inter_preimage C hCo hCc ∅ ?_
  exact Set.Subsingleton.isCompact fun a _ b _ ↦ funext fun i ↦ absurd i.2 (Finset.notMem_empty _)
end GroundTheory.Automorphic.RestrictedAddHaar
