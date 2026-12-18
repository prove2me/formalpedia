-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel27_1_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:27:40.718684+00:00
-- url     : https://prove2.me/submissions/a2749edf-57a5-4c43-aae2-39c210ec5df6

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel27_1Expr j i k = kernel27_1 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
