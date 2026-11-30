-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_530
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-19T03:08:16.499262+00:00
-- url     : https://prove2.me/submissions/aa37a06a-d5e3-44b4-95e4-8524134bc91d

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

theorem _root_.solution : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 9 6 37 degreeUnionState43_530 [37] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end
