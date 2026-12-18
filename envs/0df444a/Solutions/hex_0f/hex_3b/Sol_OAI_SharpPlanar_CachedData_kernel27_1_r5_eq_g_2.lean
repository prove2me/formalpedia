-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel27_1_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:07:47.303663+00:00
-- url     : https://prove2.me/submissions/006263ef-e24d-44d6-8697-913930a6d30c

import Mathlib
import Definitions.hex_78.hex_8f.Def_OAIQ098G1414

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
theorem _root_.solution (i k : Fin 16) : kernel27_1Expr 5 i k = kernel27_1_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
