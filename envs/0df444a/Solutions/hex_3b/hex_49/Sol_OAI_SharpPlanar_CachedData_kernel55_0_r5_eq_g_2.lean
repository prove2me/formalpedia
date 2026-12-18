-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel55_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:58:23.138112+00:00
-- url     : https://prove2.me/submissions/af7f36e0-9735-415d-a2d0-6f267aaf5407

import Mathlib
import Definitions.hex_75.hex_0e.Def_OAIQ098G1431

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
theorem _root_.solution (i k : Fin 16) : kernel55_0Expr 5 i k = kernel55_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
