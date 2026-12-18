-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density1_r5_11_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:56:47.266412+00:00
-- url     : https://prove2.me/submissions/36be28b3-01c6-4d85-8b54-e50037f5a35c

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
theorem _root_.solution : ∀ k : Fin 16, density1Expr 5 11 k = density1_r5_11 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
