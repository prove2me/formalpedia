-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.transStep_r0_3_eq_e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:13:08.274428+00:00
-- url     : https://prove2.me/submissions/8e8321e2-5bd8-425c-8ccd-1f344c37b252

import Mathlib
import Definitions.hex_c6.hex_d4.Def_OAIQ098E031

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
theorem _root_.solution : ∀ k : Fin 16, transStepExpr 0 3 k = transStep_r0_3 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
