-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel52_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:57:21.110938+00:00
-- url     : https://prove2.me/submissions/caf28d55-026d-4e2e-a554-fd71776ba0de

import Mathlib
import Definitions.hex_6c.hex_53.Def_OAIQ098G1430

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
theorem _root_.solution (i k : Fin 16) : kernel52_0Expr 5 i k = kernel52_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
