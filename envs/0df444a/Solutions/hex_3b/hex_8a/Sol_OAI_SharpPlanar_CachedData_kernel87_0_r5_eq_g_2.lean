-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel87_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:08:17.597604+00:00
-- url     : https://prove2.me/submissions/6ba9677d-3d2a-4bf4-91aa-4985485d5338

import Mathlib
import Definitions.hex_aa.hex_bd.Def_OAIQ098G1451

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
theorem _root_.solution (i k : Fin 16) : kernel87_0Expr 5 i k = kernel87_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
