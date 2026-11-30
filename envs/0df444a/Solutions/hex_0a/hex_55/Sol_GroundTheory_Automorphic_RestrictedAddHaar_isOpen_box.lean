-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedAddHaar.isOpen_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:37:22.821127+00:00
-- url     : https://prove2.me/submissions/069735c0-4cb5-436b-88d9-c83d3b046f8c

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct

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
namespace GroundTheory.Automorphic.RestrictedAddHaar
theorem _root_.solution (hCo : ∀ i, IsOpen (C i : Set (G i))) (T : Finset ι) :
    IsOpen (box C T : Set (Πʳ i, [G i, (C i : Set (G i))])) :=
  RestrictedProduct.isOpen_forall_imp_mem (R := G) (A := fun i ↦ (C i : Set (G i))) hCo
    (p := fun i ↦ i ∉ T)
end GroundTheory.Automorphic.RestrictedAddHaar
