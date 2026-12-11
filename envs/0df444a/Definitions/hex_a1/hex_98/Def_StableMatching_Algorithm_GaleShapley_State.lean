-- Prove2me | Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
-- name    : StableMatching_Algorithm_GaleShapley_State
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:43:39.831996+00:00
-- url     : https://prove2.me/theorems/a19834ff-a66f-5ff7-8725-8c3fc55daab9
-- title:
--   Gale–Shapley states and proposal history
-- statement:
--   Defines GSState, its empty initial state, next preference ranks and engagement/proposal predicates. receivesProposal and hasProposed express the steps already made from the rank data, with decidability for the algorithm's checks.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/State.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/State.lean#L6-L10, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/State.lean#L14-L15, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/State.lean#L17-L18, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/State.lean#L20-L22
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

structure GSState (smp : SMP n) where
  /-- 女性の仮の相手-/
  engaged : smp.Woman → Option smp.Man
  /-- 男性が次に提案する女性の順位-/
  nextRank : smp.Man → Fin (n + 1)

namespace GSState

def initial (smp : SMP n) : GSState smp :=
  { engaged := fun _ => none, nextRank := fun _ => 0 }

def isEngaged {smp : SMP n} (s : GSState smp) (m : smp.Man) : Prop :=
  ∃ w, s.engaged w = some m

instance {smp : SMP n} (s : GSState smp) (m : smp.Man) : Decidable (s.isEngaged m) := by
  unfold isEngaged
  infer_instance

def receivesProposal {smp : SMP n} (w : smp.Woman) (m : smp.Man)
    (cur_m : Option smp.Man) : Prop :=
  match cur_m with
  | none => true
  | some cur_m' => m ≺[w] cur_m'

instance {smp : SMP n} (w : smp.Woman) (m : smp.Man) (cur_m : Option smp.Man) :
    Decidable (receivesProposal w m cur_m) := by
  unfold receivesProposal
  match cur_m with
  | none => infer_instance
  | some cur_m' => infer_instance

def hasProposed {smp : SMP n} (s : GSState smp) (m : smp.Man) (w : smp.Woman) : Prop :=
  (s.nextRank m).val > (smp.manRank m w).val

end GSState

end SMP

end StableMatching


