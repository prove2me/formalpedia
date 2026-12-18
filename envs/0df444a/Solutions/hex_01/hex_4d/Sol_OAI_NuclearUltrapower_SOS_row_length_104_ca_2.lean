-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_length_104_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:30:18.285757+00:00
-- url     : https://prove2.me/submissions/0d49b6e6-53ce-4325-9781-9feb3925de32

import Mathlib
import Definitions.hex_09.hex_1f.Def_OAIQ229C020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
theorem _root_.solution : rowBuckets104.length = 128 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
