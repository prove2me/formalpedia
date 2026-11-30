-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_854
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T13:01:52.852592+00:00
-- url     : https://prove2.me/submissions/10ab4b65-3c30-4fcf-8384-83c2777a6e62

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_1b.hex_dc.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_855
import Theorems.hex_7a.hex_5f.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_856
import Theorems.hex_55.hex_2d.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_857
import Theorems.hex_45.hex_88.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_858
import Theorems.hex_ae.hex_06.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_863
import Theorems.hex_be.hex_0b.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_869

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

lemma degreeUnionBranch62_854_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 11 39 9 degreeUnionState62_854 [9,14] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 9 at hb
  change 39 ≤ 11*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_855
  · exact degreeUnionBranch62_856
  · exact degreeUnionBranch62_857
  · exact degreeUnionBranch62_858
  · exact degreeUnionBranch62_863
  · exact degreeUnionBranch62_869

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_854_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_854_oai
