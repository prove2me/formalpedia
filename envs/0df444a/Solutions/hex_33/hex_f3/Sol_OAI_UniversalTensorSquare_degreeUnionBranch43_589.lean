-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_589
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-19T03:07:51.873275+00:00
-- url     : https://prove2.me/submissions/3842c387-62de-4280-8713-e2139ddeb9a7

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

theorem _root_.solution : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 10 22 21 degreeUnionState43_589 [21] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end
