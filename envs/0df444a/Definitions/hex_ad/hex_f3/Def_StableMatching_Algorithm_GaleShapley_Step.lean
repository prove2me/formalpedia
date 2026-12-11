-- Prove2me | Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
-- name    : StableMatching_Algorithm_GaleShapley_Step
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:44:17.946405+00:00
-- url     : https://prove2.me/theorems/adf3c3c3-817b-56c4-bd7c-26bef8acfa35
-- title:
--   The effect of a Gale–Shapley proposal
-- statement:
--   Defines proposedWoman and proposeStep. The step advances the proposing man's rank, compares the proposal to the woman's current engagement if any, and maintains the other engagements. The accompanying equations isolate the changes needed in invariant proofs.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/Step.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/Step.lean#L7-L10, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/Step.lean#L12-L20, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/Step.lean#L22-L26, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/Step.lean#L28-L40
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace GSState

def proposedWoman {smp : SMP n} (s : smp.GSState) (m : smp.Man)
    (hnext : s.nextRank m < n) : smp.Woman :=
  let rank : Fin n := ⟨s.nextRank m, hnext⟩
  smp.womanAtRank m rank

def proposeStep {smp : SMP n} (s : smp.GSState) (m : smp.Man)
    (hnext : s.nextRank m < n) : GSState smp :=
  let w := s.proposedWoman m hnext
  let currentEngagement := s.engaged w
  let next : Fin (n + 1) := ⟨(s.nextRank m).val + 1, by omega⟩
  let nextRank := fun m' => if m' = m then next else s.nextRank m'
  let changed_engaged := fun w' => if w' = w then some m else s.engaged w'
  let new_engaged := if receivesProposal w m currentEngagement then changed_engaged else s.engaged
  { engaged := new_engaged, nextRank }

theorem proposeStep_nextRank {smp : SMP n} (s : GSState smp) (m : smp.Man)
    (hnext : s.nextRank m < n) :
    (proposeStep s m hnext).nextRank =
      fun m' => if m' = m then ⟨(s.nextRank m).val + 1, by omega⟩ else s.nextRank m' := by
  simp only [proposeStep]

theorem proposeStep_engaged_of_ne {smp : SMP n} (s : GSState smp) (m : smp.Man)
    (hnext : s.nextRank m < n) (w' : smp.Woman) :
    w' ≠ s.proposedWoman m hnext →
    (proposeStep s m hnext).engaged w' = s.engaged w' := by
  unfold proposeStep
  simp
  intro hw
  set proposed_w := s.proposedWoman m hnext with hproposed_w
  set changed_engaged := fun w' => if w' = proposed_w then some m else s.engaged w' with hchanged
  if h : receivesProposal proposed_w m (s.engaged proposed_w) then
    simp [h, hchanged, hw]
  else
    simp [h]

end GSState

end SMP

end StableMatching


