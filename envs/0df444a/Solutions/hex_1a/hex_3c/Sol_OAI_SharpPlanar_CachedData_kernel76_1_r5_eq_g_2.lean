-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel76_1_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:28:20.417291+00:00
-- url     : https://prove2.me/submissions/46d8410d-2244-40b6-af6c-2b2ffb441c1e

import Mathlib
import Definitions.hex_b8.hex_7c.Def_OAIQ098G1445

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
theorem _root_.solution (i k : Fin 16) : kernel76_1Expr 5 i k = kernel76_1_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
