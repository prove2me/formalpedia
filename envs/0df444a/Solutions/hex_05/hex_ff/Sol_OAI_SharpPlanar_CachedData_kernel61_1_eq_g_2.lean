-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel61_1_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:20:04.330201+00:00
-- url     : https://prove2.me/submissions/6102a04e-8c10-4926-95ed-75c12b1494d3

import Mathlib
import Definitions.hex_4b.hex_4e.Def_OAIQ098G1434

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel61_1Expr j i k = kernel61_1 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
