-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.transStep_r5_13_eq_e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:04:05.551712+00:00
-- url     : https://prove2.me/submissions/c24ec0f2-5ab1-4ebd-bc9f-250bdd6a011a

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
theorem _root_.solution : ∀ k : Fin 16, transStepExpr 5 13 k = transStep_r5_13 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
