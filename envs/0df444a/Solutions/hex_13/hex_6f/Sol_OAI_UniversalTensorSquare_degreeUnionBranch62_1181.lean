-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_1181
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T06:22:03.635284+00:00
-- url     : https://prove2.me/submissions/af9d50d3-9abd-44b9-be55-c0e9696864d6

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

lemma degreeUnionBranch62_1181_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 24 5 degreeUnionState62_1181 [5,10,10,13] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_1181_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_1181_oai
