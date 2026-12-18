-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel52_0_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:02:03.748631+00:00
-- url     : https://prove2.me/submissions/75b00148-442f-443e-b62b-458d70a9bdb5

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel52_0Expr j i k = kernel52_0 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
