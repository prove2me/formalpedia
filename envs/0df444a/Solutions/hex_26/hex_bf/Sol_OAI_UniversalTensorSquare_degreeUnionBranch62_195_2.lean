-- Prove2me | solution 2 for OAI.UniversalTensorSquare.degreeUnionBranch62_195
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T16:43:07.767504+00:00
-- url     : https://prove2.me/submissions/399c3b72-2ed0-4d27-a1b7-b04801d306ca

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_78.hex_d1.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_196
import Theorems.hex_99.hex_cd.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_197
import Theorems.hex_65.hex_6b.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_198
import Theorems.hex_7b.hex_eb.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_199
import Theorems.hex_ee.hex_97.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_200
import Theorems.hex_95.hex_e5.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_201
import Theorems.hex_45.hex_fc.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_202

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

lemma degreeUnionBranch62_195_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 9 30 10 degreeUnionState62_195 [10,10,12] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 10 at hb
  change 30 ≤ 9*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_196
  · exact degreeUnionBranch62_197
  · exact degreeUnionBranch62_198
  · exact degreeUnionBranch62_199
  · exact degreeUnionBranch62_200
  · exact degreeUnionBranch62_201
  · exact degreeUnionBranch62_202

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_195_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_195_oai
