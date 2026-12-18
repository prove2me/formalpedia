-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density1_r1_14_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:35:41.021695+00:00
-- url     : https://prove2.me/submissions/33b4fc32-63d5-4ca9-8b76-972cc2dbe7e1

import Mathlib
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397
import Definitions.hex_5e.hex_ca.Def_OAIQ098G398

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
theorem _root_.solution : ∀ k : Fin 16, density1Expr 1 14 k = density1_r1_14 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
