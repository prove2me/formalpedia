-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_546
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T10:49:26.353228+00:00
-- url     : https://prove2.me/submissions/beac8f61-bc81-4e37-b0c7-88852ee07041

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_22.hex_f1.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_553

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

lemma degreeUnionBranch62_547 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 37 4 degreeUnionState62_547 [4,10,11] = true := by
  decide +kernel

lemma degreeUnionBranch62_548 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 36 5 degreeUnionState62_548 [5,10,11] = true := by
  decide +kernel

lemma degreeUnionBranch62_549 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 35 6 degreeUnionState62_549 [6,10,11] = true := by
  decide +kernel

lemma degreeUnionBranch62_550 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 34 7 degreeUnionState62_550 [7,10,11] = true := by
  decide +kernel

lemma degreeUnionBranch62_551 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 33 8 degreeUnionState62_551 [8,10,11] = true := by
  decide +kernel

lemma degreeUnionBranch62_552 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 32 9 degreeUnionState62_552 [9,10,11] = true := by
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

lemma degreeUnionBranch62_546_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 11 41 10 degreeUnionState62_546 [10,11] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 10 at hb
  change 41 ≤ 11*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_547
  · exact degreeUnionBranch62_548
  · exact degreeUnionBranch62_549
  · exact degreeUnionBranch62_550
  · exact degreeUnionBranch62_551
  · exact degreeUnionBranch62_552
  · exact degreeUnionBranch62_553

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_546_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_546_oai
