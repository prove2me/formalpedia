-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_270
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T08:31:18.730481+00:00
-- url     : https://prove2.me/submissions/69ece256-d6dd-4cf1-83db-6c29801f944b

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_27.hex_64.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_273
import Theorems.hex_3c.hex_1c.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_278

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeLeaves62
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Leaves 62. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch62_271 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 9 36 5 degreeUnionState62_271 [5,8,13] = true := by
  decide +kernel

lemma degreeUnionBranch62_272 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 9 35 6 degreeUnionState62_272 [6,8,13] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Support_SplitUnionRowChecker
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Split Union Row Checker. -/

section

namespace UniversalTensorSquare

lemma checkRegionPrefixes_step (P : List ℕ → Bool) (k n upper : ℕ)
    (regions : List PrefixRegion) (pref : List ℕ)
    (hc : ∀ a, max 1 (n/(k+1)) ≤ a → a ≤ min n upper → n ≤ (k+1)*a →
      checkRegionPrefixes P k (n-a) a
        (nextRegions a (liveRegions (k+1) n upper regions)) (a::pref) = true) :
    checkRegionPrefixes P (k+1) n upper regions pref = true := by
  rw [checkRegionPrefixes]
  split_ifs with hnone
  · rfl
  · apply List.all_eq_true.mpr
    intro a ha
    have ha' := List.mem_range'_1.mp ha
    split_ifs with hn
    · apply hc a ha'.1 ?_ hn
      omega
    · rfl

end UniversalTensorSquare
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeRegions62
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Regions 62. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch62_270_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 41 8 degreeUnionState62_270 [8,13] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 4 ≤ a at ha
  change a ≤ 8 at hb
  change 41 ≤ 10*a at hn
  have hlo : 5 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_271
  · exact degreeUnionBranch62_272
  · exact degreeUnionBranch62_273
  · exact degreeUnionBranch62_278

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_270_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_270_oai
