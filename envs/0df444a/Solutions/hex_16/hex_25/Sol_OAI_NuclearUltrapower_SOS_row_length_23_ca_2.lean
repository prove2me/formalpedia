-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_length_23_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:17:16.620551+00:00
-- url     : https://prove2.me/submissions/9512a246-299d-4312-a5a0-2d308db515bd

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
theorem _root_.solution : rowBuckets23.length = 128 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
