-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel84_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:34:20.337972+00:00
-- url     : https://prove2.me/submissions/7f28a07f-f3ca-467b-82a7-a42f2cd095b9

import Mathlib
import Definitions.hex_94.hex_d0.Def_OAIQ098G1448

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
theorem _root_.solution (i k : Fin 16) : kernel84_0Expr 5 i k = kernel84_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
