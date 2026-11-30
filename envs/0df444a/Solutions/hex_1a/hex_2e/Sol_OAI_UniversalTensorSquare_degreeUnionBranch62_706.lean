-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_706
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T11:49:40.496039+00:00
-- url     : https://prove2.me/submissions/7b08ba93-fb5a-48a3-8d33-e7f399f9577c

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022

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

lemma degreeUnionBranch62_706_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 26 12 degreeUnionState62_706 [12,12,12] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_706_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_706_oai
