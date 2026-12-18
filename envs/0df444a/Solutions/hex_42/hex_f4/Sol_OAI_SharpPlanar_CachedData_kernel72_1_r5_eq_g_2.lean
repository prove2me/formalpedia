-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel72_1_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:01:11.671938+00:00
-- url     : https://prove2.me/submissions/28ab0a34-1569-43e9-8832-0152f77a7e76

import Mathlib
import Definitions.hex_0f.hex_c7.Def_OAIQ098G1442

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
theorem _root_.solution (i k : Fin 16) : kernel72_1Expr 5 i k = kernel72_1_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
