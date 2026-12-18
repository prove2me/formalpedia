-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density1_r5_13_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:59:25.23695+00:00
-- url     : https://prove2.me/submissions/9664cc0e-6063-45bf-968a-49972e49da34

import Mathlib
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397
import Definitions.hex_b4.hex_35.Def_OAIQ098G406

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
theorem _root_.solution : ∀ k : Fin 16, density1Expr 5 13 k = density1_r5_13 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
