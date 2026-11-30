-- Prove2me | solution 1 for GlobalTheory.BadShare.CoDiag.edge_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:42:02.59496+00:00
-- url     : https://prove2.me/submissions/8c3d5b90-6e48-47d2-a7b1-b07330559770

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_8c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShape

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.CoDiag
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.CoDiag
theorem _root_.solution (L : Lev g N) (a a' b : Fin N) (h : L.Edge a b) (h' : L.Edge a' b) : a = a' := by
  unfold Lev.Edge at h h'
  apply Fin.ext
  split_ifs at h h' <;> omega
end GlobalTheory.BadShare.CoDiag
