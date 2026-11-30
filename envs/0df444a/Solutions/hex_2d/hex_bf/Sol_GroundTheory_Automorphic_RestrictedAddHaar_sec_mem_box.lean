-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedAddHaar.sec_mem_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:46:53.719495+00:00
-- url     : https://prove2.me/submissions/753b70e8-32ef-4a4b-9a28-44ee8abe431c

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Theorems.hex_3c.hex_b3.Thm_GroundTheory_Automorphic_RestrictedAddHaar_sec_apply
import Theorems.hex_b2.hex_0c.Thm_GroundTheory_Automorphic_RestrictedHaar_sec_apply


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
namespace GroundTheory.Automorphic.RestrictedAddHaar
theorem _root_.solution (T : Finset ι) (a : (i : T) → G i) : sec C T a ∈ box C T := by
  intro i hi
  rw [sec_apply, secFun_of_notMem a hi]
  exact (C i).zero_mem
end GroundTheory.Automorphic.RestrictedAddHaar
