-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel45_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:53:43.362801+00:00
-- url     : https://prove2.me/submissions/5fd240f4-d59a-471d-a856-cb2472b3e66c

import Mathlib
import Definitions.hex_50.hex_95.Def_OAIQ098G1424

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
theorem _root_.solution (i k : Fin 16) : kernel45_0Expr 5 i k = kernel45_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
