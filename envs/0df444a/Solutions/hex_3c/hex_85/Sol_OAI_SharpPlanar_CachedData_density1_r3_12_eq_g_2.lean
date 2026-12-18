-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density1_r3_12_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:55:16.668751+00:00
-- url     : https://prove2.me/submissions/0e0bfdab-ff5c-4b27-b590-7521622151b0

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
theorem _root_.solution : ∀ k : Fin 16, density1Expr 3 12 k = density1_r3_12 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
