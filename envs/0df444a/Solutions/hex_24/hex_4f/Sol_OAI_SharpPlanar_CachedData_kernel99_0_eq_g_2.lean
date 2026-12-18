-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel99_0_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:55:16.000506+00:00
-- url     : https://prove2.me/submissions/e3fd5844-91a8-4135-8a2e-6d6f4217a463

import Mathlib
import Definitions.hex_25.hex_5a.Def_OAIQ098G1457
import Definitions.hex_58.hex_68.Def_OAIQ098G1458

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel99_0Expr j i k = kernel99_0 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
