-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.bucket_aug_120_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:35:25.617482+00:00
-- url     : https://prove2.me/submissions/f8fb68a8-9401-4dbe-8a70-c40012d44dbe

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
theorem _root_.solution : ((residualBucket 120).map Prod.snd).sum = -95260540 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
