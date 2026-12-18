-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel51_1_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:56:47.236772+00:00
-- url     : https://prove2.me/submissions/a6e6cf21-22c3-44ef-9db9-b37b63308ec7

import Mathlib
import Definitions.hex_37.hex_d2.Def_OAIQ098G1427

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
theorem _root_.solution (i k : Fin 16) : kernel51_1Expr 5 i k = kernel51_1_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
