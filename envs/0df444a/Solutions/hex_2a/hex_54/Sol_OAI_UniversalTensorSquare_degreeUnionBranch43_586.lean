-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_586
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-19T03:07:59.714969+00:00
-- url     : https://prove2.me/submissions/621d0aeb-4b13-42ec-94cb-8153a9bf6c8a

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

theorem _root_.solution : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 10 25 18 degreeUnionState43_586 [18] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end
