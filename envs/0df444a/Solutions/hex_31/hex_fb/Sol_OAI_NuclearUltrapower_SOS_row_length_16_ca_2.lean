-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_length_16_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:03:32.804747+00:00
-- url     : https://prove2.me/submissions/971fd357-ade5-4144-a273-5011669af274

import Mathlib
import Definitions.hex_e3.hex_c1.Def_OAIQ229C013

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
theorem _root_.solution : rowBuckets16.length = 128 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
