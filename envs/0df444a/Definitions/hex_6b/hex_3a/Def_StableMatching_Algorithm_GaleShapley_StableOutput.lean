-- Prove2me | Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
-- name    : StableMatching_Algorithm_GaleShapley_StableOutput
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:48:01.329155+00:00
-- url     : https://prove2.me/theorems/6b3a2b79-aafa-5ae4-8ef0-8a95e65f3f58
-- title:
--   Stability and existence from Gale–Shapley
-- statement:
--   Provides stable_of_noProposingMan, the GaleShapley output and the public galeShapley stable matching constructor, as well as exists_stable_matching. Stability follows from proposal order and the invariant that each woman keeps her best proposal, ruling out a blocking pair at termination.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/StableOutput.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/StableOutput.lean#L7-L31, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/StableOutput.lean#L33-L39, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/StableOutput.lean#L41-L43, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/StableOutput.lean#L47-L49
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace GSState

/-- 提案男性がいないならマッチングは安定である-/
theorem stable_of_noProposingMan
    {smp : SMP n}
    (s : ValidGSState smp)
    (hno : noProposingMan s) :
    (matching_of_noProposingMan s hno).IsStable := by
  set matching := matching_of_noProposingMan s hno with hmatching
  unfold Matching.IsStable
  intro m w blocking
  unfold Matching.IsBlockingPair at blocking
  set m_partner := matching.partnerOfMan m with hm_partner
  set w_partner := matching.partnerOfWoman w with hw_partner
  have hm_engaged : s.state.engaged m_partner = some m := engaged_of_matched_partner_of_man s hno m m_partner rfl
  have hw_engaged : s.state.engaged w = some w_partner := engaged_of_matched_partner_of_woman s hno w_partner w rfl
  have w_nextRank := s.nextRank_gt_engagedRank m m_partner hm_engaged
  -- ここまでからmはwに対して提案をしていることがわかる
  have mProposed_w : s.state.hasProposed m w := by
    unfold hasProposed
    have := blocking.left
    unfold Man.Prefers at this
    omega
  have w_bestproposal := s.bestProposal m w mProposed_w
  simp [hw_engaged] at w_bestproposal
  unfold Woman.Prefers Woman.PrefersOrEqual at *
  omega

/-- GaleShapleyアルゴリズム-/
def GaleShapley (smp : SMP n) : StableMatching smp :=
  let s : ValidGSState smp := GSloop (n * n + 1)
  have hno : noProposingMan s := GSloop_terminates_at_n2_plus_1
  let matching := matching_of_noProposingMan s hno
  have hstable : matching.IsStable := stable_of_noProposingMan s hno
  { matching := matching, isStable := hstable }

/-- 安定マッチングの存在性-/
theorem exists_stable_matching (smp : SMP n) : Nonempty (StableMatching smp) :=
  ⟨GaleShapley smp⟩

end GSState

/-- 男性提案型の Gale–Shapley アルゴリズムで安定マッチングを求める。 -/
def galeShapley (smp : SMP n) : StableMatching smp :=
  GSState.GaleShapley smp

end SMP

end StableMatching


