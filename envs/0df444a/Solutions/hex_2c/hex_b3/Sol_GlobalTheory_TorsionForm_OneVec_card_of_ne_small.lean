-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.card_of_ne_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:15:04.807952+00:00
-- url     : https://prove2.me/submissions/7264b579-4606-44af-98e8-37550b3a9c6f

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_66.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiPullBaseComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
namespace GlobalTheory.TorsionForm.OneVec
theorem _root_.solution (S : Finset (Fin (1 + 1))) (h0 : ¬ S = ∅)
    (h1 : ¬ S = {Fin.castAdd 1 (0 : Fin 1)}) (h2 : ¬ S = {Fin.natAdd 1 (0 : Fin 1)}) :
    S.card = 2 := by
  revert h0 h1 h2
  revert S
  decide
end GlobalTheory.TorsionForm.OneVec
