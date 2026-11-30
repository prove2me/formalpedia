-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_577
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-19T05:11:30.902082+00:00
-- url     : https://prove2.me/submissions/9c3d2d30-c080-4230-b81b-0be3e48e7ec7

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace UniversalTensorSquare

theorem _root_.solution : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 29 11 degreeUnionState62_577 [11,11,11] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end
