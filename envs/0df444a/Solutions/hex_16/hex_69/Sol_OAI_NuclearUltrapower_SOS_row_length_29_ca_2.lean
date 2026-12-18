-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_length_29_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:13:57.065406+00:00
-- url     : https://prove2.me/submissions/2711a2af-4993-4075-9afc-025fb836eeb5

import Mathlib
import Definitions.hex_a4.hex_22.Def_OAIQ229C021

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
theorem _root_.solution : rowBuckets29.length = 128 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
