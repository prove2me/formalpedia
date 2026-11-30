-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_203
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T08:10:07.406428+00:00
-- url     : https://prove2.me/submissions/be964425-2b86-4c40-80e4-9af7f28cb1ed

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_c0.hex_c8.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_204
import Theorems.hex_55.hex_bc.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_205
import Theorems.hex_23.hex_3a.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_207
import Theorems.hex_b8.hex_74.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_212
import Theorems.hex_01.hex_b7.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_218
import Theorems.hex_5d.hex_a3.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_225
import Theorems.hex_f9.hex_0c.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_233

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

lemma degreeUnionBranch62_206 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 9 33 6 degreeUnionState62_206 [6,11,12] = true := by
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

lemma degreeUnionBranch62_203_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 39 11 degreeUnionState62_203 [11,12] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 11 at hb
  change 39 ≤ 10*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_204
  · exact degreeUnionBranch62_205
  · exact degreeUnionBranch62_206
  · exact degreeUnionBranch62_207
  · exact degreeUnionBranch62_212
  · exact degreeUnionBranch62_218
  · exact degreeUnionBranch62_225
  · exact degreeUnionBranch62_233

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_203_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_203_oai
