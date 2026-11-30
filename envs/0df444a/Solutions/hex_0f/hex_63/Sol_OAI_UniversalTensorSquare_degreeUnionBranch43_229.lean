-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_229
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T02:30:33.148982+00:00
-- url     : https://prove2.me/submissions/a7c6b1e1-dcf9-4ce0-8410-02a57eb3d785

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_3a.hex_c7.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_230
import Theorems.hex_2c.hex_39.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_231
import Theorems.hex_e5.hex_43.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_232
import Theorems.hex_3e.hex_f8.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_233
import Theorems.hex_f2.hex_13.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_234
import Theorems.hex_7e.hex_c3.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_235
import Theorems.hex_16.hex_5c.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_236
import Theorems.hex_2c.hex_2e.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_237
import Theorems.hex_d5.hex_08.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_238
import Theorems.hex_dc.hex_0a.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_239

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
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeRegions43
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Regions 43. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch43_229_oai : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 8 30 13 degreeUnionState43_229 [13] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 13 at hb
  change 30 ≤ 8*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch43_230
  · exact degreeUnionBranch43_231
  · exact degreeUnionBranch43_232
  · exact degreeUnionBranch43_233
  · exact degreeUnionBranch43_234
  · exact degreeUnionBranch43_235
  · exact degreeUnionBranch43_236
  · exact degreeUnionBranch43_237
  · exact degreeUnionBranch43_238
  · exact degreeUnionBranch43_239

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch43_229_oai := @OAI.UniversalTensorSquare.degreeUnionBranch43_229_oai
