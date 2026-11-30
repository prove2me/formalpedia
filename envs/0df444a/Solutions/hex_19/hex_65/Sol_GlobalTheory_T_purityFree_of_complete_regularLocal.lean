-- Prove2me | solution 1 for GlobalTheory.T.purityFree_of_complete_regularLocal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:54:48.023456+00:00
-- url     : https://prove2.me/submissions/5447afb7-ec50-4aee-8d77-032b5b0adeea

import Mathlib
import Definitions.hex_24.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFreeOfCompleteRegularLocal
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_78.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFreeOfCompleteRegularLocalStatement
import Theorems.hex_bf.hex_a0.Thm_GlobalTheory_PurityStep_purityFree_of_complete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], (∀ (S : Type) [CommRing S] [IsRegularLocalRing S], IsAdicComplete (maximalIdeal S) S → ringKrullDim S = ringKrullDim R → GlobalTheory.PurityFree S) → GlobalTheory.PurityFree R := by
  first | exact @GlobalTheory.PurityStep.purityFree_of_complete | exact GlobalTheory.PurityStep.purityFree_of_complete | (intros; apply GlobalTheory.PurityStep.purityFree_of_complete <;> assumption)
end _root_.GlobalTheory.T
