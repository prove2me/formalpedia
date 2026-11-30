-- Prove2me | solution 1 for GlobalTheory.T.exists_maximal_subfield_missing_elem_expOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:21:42.510167+00:00
-- url     : https://prove2.me/submissions/7d1380b3-33cf-4b9a-a710-184874e8bec8

import Mathlib
import Definitions.hex_ed.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalSubfieldMissingElemExpOne
import Definitions.hex_c2.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalSubfieldMissingElemExpOneStatement
import Theorems.hex_25.hex_aa.Thm_GlobalTheory_cfmax_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (F : Subfield K), (∀ y : K, y ^ p ∈ F) → ∀ f : K, f ∉ F → ∃ L : Subfield K, F ≤ L ∧ f ∉ L ∧ IntermediateField.adjoin L ({f} : Set K) = ⊤ := by
  first | exact @GlobalTheory.cfmax_main | exact GlobalTheory.cfmax_main | (intros; apply GlobalTheory.cfmax_main <;> assumption)
end _root_.GlobalTheory.T
