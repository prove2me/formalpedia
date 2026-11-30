-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_67
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-19T03:49:21.924211+00:00
-- url     : https://prove2.me/submissions/ca1f60ff-9b20-4cf5-b0e7-65597a080893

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

theorem _root_.solution : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 7 28 15 degreeUnionState43_67 [15] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end
