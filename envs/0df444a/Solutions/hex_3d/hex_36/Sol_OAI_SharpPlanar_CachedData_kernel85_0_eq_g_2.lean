-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel85_0_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:53:04.322532+00:00
-- url     : https://prove2.me/submissions/e3b42df4-c032-40ee-820b-69f1a1dc6a3b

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel85_0Expr j i k = kernel85_0 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
