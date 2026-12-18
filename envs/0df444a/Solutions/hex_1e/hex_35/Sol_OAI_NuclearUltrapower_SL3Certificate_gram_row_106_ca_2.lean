-- Prove2me | solution 2 for OAI.NuclearUltrapower.SL3Certificate.gram_row_106_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:53:03.696259+00:00
-- url     : https://prove2.me/submissions/9ef334d9-d112-4b94-ac9f-0425be6a2728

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
theorem _root_.solution : columns.map (dot q106) = g106 := by
  decide
end NuclearUltrapower.SL3Certificate
end

end OAI
end
