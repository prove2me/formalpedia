-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.transStep_r1_10_eq_e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:30:17.091674+00:00
-- url     : https://prove2.me/submissions/47b835fb-1fb5-4721-8d2a-cde01aae193d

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
theorem _root_.solution : ∀ k : Fin 16, transStepExpr 1 10 k = transStep_r1_10 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
