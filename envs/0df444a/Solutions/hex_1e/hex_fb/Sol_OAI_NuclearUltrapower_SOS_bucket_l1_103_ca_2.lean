-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.bucket_l1_103_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:59:56.440814+00:00
-- url     : https://prove2.me/submissions/f6aed3ec-54bf-4966-b7ec-f61dfced4e97

import Mathlib
import Definitions.hex_4f.hex_c0.Def_OAIQ229C027

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

attribute [-instance] _root_.OAI.NuclearUltrapower.strongDualInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
theorem _root_.solution : intL1 (residualBucket 103) = 352636540 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
