-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density1_r3_13_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:36:07.078369+00:00
-- url     : https://prove2.me/submissions/884f05ca-91ae-40bf-83a0-3d318394c434

import Mathlib
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397
import Definitions.hex_88.hex_e3.Def_OAIQ098G402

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
theorem _root_.solution : ∀ k : Fin 16, density1Expr 3 13 k = density1_r3_13 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
