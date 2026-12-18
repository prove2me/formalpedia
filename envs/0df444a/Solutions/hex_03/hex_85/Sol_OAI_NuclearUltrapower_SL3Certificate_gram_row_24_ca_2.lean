-- Prove2me | solution 2 for OAI.NuclearUltrapower.SL3Certificate.gram_row_24_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:08:52.375774+00:00
-- url     : https://prove2.me/submissions/8e1f2c34-1f51-4364-823b-c8189174900d

import Mathlib
import Definitions.hex_4d.hex_47.Def_OAIQ229C004
import Definitions.hex_64.hex_30.Def_OAIQ229C005

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SL3Certificate
theorem _root_.solution : columns.map (dot q24) = g24 := by
  decide
end NuclearUltrapower.SL3Certificate
end

end OAI
end
