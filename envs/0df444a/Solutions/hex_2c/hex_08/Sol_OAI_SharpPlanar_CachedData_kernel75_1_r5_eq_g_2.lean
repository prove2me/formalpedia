-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel75_1_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:26:20.799518+00:00
-- url     : https://prove2.me/submissions/e43eacda-287e-4e5a-a3f6-feca969d56f3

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
theorem _root_.solution (i k : Fin 16) : kernel75_1Expr 5 i k = kernel75_1_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
