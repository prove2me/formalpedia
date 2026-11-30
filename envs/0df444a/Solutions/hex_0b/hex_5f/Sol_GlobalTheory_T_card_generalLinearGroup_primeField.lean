-- Prove2me | solution 1 for GlobalTheory.T.card_generalLinearGroup_primeField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:08:56.430589+00:00
-- url     : https://prove2.me/submissions/e86b9575-3ff4-40d3-9657-540bd7fc0ced

import Mathlib
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardGeneralLinearGroupPrimeField
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_86.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardGeneralLinearGroupPrimeFieldStatement
import Theorems.hex_bf.hex_e8.Thm_GlobalTheory_BadShare_card_GG_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (N : ℕ), Fintype.card (GG g N) = g ^ (N * (N - 1) / 2) * ∏ i ∈ Finset.range N, (g ^ (i + 1) - 1) := by
  first | exact @GlobalTheory.BadShare.card_GG_eq | exact GlobalTheory.BadShare.card_GG_eq | (intros; apply GlobalTheory.BadShare.card_GG_eq <;> assumption)
end _root_.GlobalTheory.T
