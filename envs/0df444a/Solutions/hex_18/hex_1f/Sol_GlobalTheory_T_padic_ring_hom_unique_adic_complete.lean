-- Prove2me | solution 1 for GlobalTheory.T.padic_ring_hom_unique_adic_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:12:56.525377+00:00
-- url     : https://prove2.me/submissions/21386722-9126-4dc8-9646-62032e3fbb5e

import Mathlib
import Definitions.hex_7e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomUniqueAdicComplete
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_a8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomUniqueAdicCompleteStatement
import Theorems.hex_1f.hex_27.Thm_GlobalTheory_padic_ringHom_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], (∀ f : ℤ_[p] →+* O, f = padicToO p O) ∧ ∀ (h : ℕ) (f : ℤ_[p] →+* Matrix (Fin h) (Fin h) O) (c : ℤ_[p]), f c = padicToO p O c • (1 : Matrix (Fin h) (Fin h) O) := by
  first | exact @GlobalTheory.padic_ringHom_unique | exact GlobalTheory.padic_ringHom_unique | (intros; apply GlobalTheory.padic_ringHom_unique <;> assumption)
end _root_.GlobalTheory.T
