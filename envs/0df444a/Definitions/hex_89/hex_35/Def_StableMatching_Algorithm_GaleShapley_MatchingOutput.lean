-- Prove2me | Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
-- name    : StableMatching_Algorithm_GaleShapley_MatchingOutput
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:47:36.080722+00:00
-- url     : https://prove2.me/theorems/8935be82-f856-53c6-9712-b4c3ec603d23
-- title:
--   Extracting a complete matching from the terminal state
-- statement:
--   Constructs the engaged-partner function when there is no proposing man and proves it is injective and surjective. matching_of_noProposingMan turns the function into a matching equivalence, with recovery lemmas for both partner lookups.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/MatchingOutput.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/MatchingOutput.lean#L7-L16, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/MatchingOutput.lean#L18-L30, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/MatchingOutput.lean#L32-L43, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/MatchingOutput.lean#L45-L61
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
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

/-- 提案男性がいないなら女性から男性への関数が存在する -/
def engaged_function_of_noProposingMan
    {smp : SMP n}
    (s : ValidGSState smp)
    (hno : noProposingMan s) :
    smp.Woman → smp.Man :=
  fun w => (s.state.engaged w).get (by
    obtain ⟨m, hm⟩ := allWomenEngaged_of_noProposingMan s hno w
    simp [hm]
  )

/-- 提案男性がいないなら女性から男性への関数は単射である -/
theorem injective_engaged_function_of_noProposingMan
    {smp : SMP n}
    (s : ValidGSState smp)
    (hno : noProposingMan s) :
    Function.Injective (engaged_function_of_noProposingMan s hno) := by
  intro w₁ w₂ h
  obtain ⟨m₁, hm₁⟩ := allWomenEngaged_of_noProposingMan s hno w₁
  obtain ⟨m₂, hm₂⟩ := allWomenEngaged_of_noProposingMan s hno w₂
  unfold engaged_function_of_noProposingMan at h
  simp [hm₁, hm₂] at h
  rw [← h] at hm₂
  exact s.validEngagement w₁ w₂ m₁ hm₁ hm₂

/-- 提案男性がいないなら女性から男性への関数は全単射である -/
theorem surjective_engaged_function_of_noProposingMan
    {smp : SMP n}
    (s : ValidGSState smp)
    (hno : noProposingMan s) :
    Function.Bijective (engaged_function_of_noProposingMan s hno) := by
  have inj := injective_engaged_function_of_noProposingMan s hno

  have same_card : Fintype.card smp.Man = Fintype.card smp.Woman := by rw [smp.card_man, smp.card_woman]

  exact (Fintype.bijective_iff_injective_and_card (engaged_function_of_noProposingMan s hno)).mpr
    ⟨inj, same_card.symm⟩

/-- 提案男性がいないならマッチングを与える -/
def matching_of_noProposingMan
    {smp : SMP n}
    (s : ValidGSState smp)
    (hno : noProposingMan s) :
    Matching smp :=
  let f := engaged_function_of_noProposingMan s hno
  let f_bij := surjective_engaged_function_of_noProposingMan s hno
  -- 逆写像を作る必要がある
  let f_inv := Fintype.bijInv f_bij
  let equiv : smp.Man ≃ smp.Woman := {
    toFun := f_inv
    invFun := f
    left_inv := Fintype.rightInverse_bijInv f_bij
    right_inv := Fintype.leftInverse_bijInv f_bij
  }
  { equiv }

theorem engaged_of_matched_partner_of_man
    (s : ValidGSState smp)
    (hno : noProposingMan s)
    (m : smp.Man)
    (w : smp.Woman)
    (hmatch :
      (matching_of_noProposingMan s hno).partnerOfMan m = w) :
    s.state.engaged w = some m := by
  set matching := matching_of_noProposingMan s hno with hmatching
  set w_to_m := engaged_function_of_noProposingMan s hno with hw_to_m
  have : s.state.engaged w = some (w_to_m w) := by
    simp [hw_to_m]
    unfold engaged_function_of_noProposingMan
    simp
  have hinv : w_to_m (matching.partnerOfMan m) = m := matching.equiv.symm_apply_apply m
  rw [hmatch] at hinv
  rw [hinv] at this
  exact this

theorem engaged_of_matched_partner_of_woman
    (s : ValidGSState smp)
    (hno : noProposingMan s)
    (m : smp.Man)
    (w : smp.Woman)
    (hmatch :
      (matching_of_noProposingMan s hno).partnerOfWoman w = m) :
    s.state.engaged w = some m := by
  set w_to_m := engaged_function_of_noProposingMan s hno with hw_to_m
  have : s.state.engaged w = some (w_to_m w) := by
    simp [hw_to_m]
    unfold engaged_function_of_noProposingMan
    simp
  simp [this]
  rw [←hmatch]
  simp [w_to_m, Matching.partnerOfWoman, matching_of_noProposingMan]

end GSState

end SMP

end StableMatching


