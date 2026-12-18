-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_length_31_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:15:17.000222+00:00
-- url     : https://prove2.me/submissions/aec9800c-5f59-41cb-9399-60c60ae8138a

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
theorem _root_.solution : rowBuckets31.length = 128 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
