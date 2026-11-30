-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_833
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T12:40:24.291058+00:00
-- url     : https://prove2.me/submissions/20e25e77-6605-4a3d-b5ac-810860505cac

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

lemma degreeUnionBranch62_833_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 23 13 degreeUnionState62_833 [13,13,13] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_833_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_833_oai
