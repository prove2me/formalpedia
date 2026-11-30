-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch26_85
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T01:31:14.871966+00:00
-- url     : https://prove2.me/submissions/b3adeb74-3487-4dd3-87f8-986d07aca943

import Mathlib
import Definitions.hex_0b.hex_7c.Def_OAIQ259US008
import Definitions.hex_54.hex_41.Def_OAIQ259US022

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeLeaves26
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Leaves 26. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch26_85_oai : checkRegionPrefixes (quickResidual 4 8 degreeQs26 degreeTree26) 18 26 25 degreeHalfRegions26 [] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch26_85_oai := @OAI.UniversalTensorSquare.degreeUnionBranch26_85_oai
