-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density0_r1_13_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:28:20.512011+00:00
-- url     : https://prove2.me/submissions/483578a2-a94c-48a9-97d2-ebc4448d9f01

import Mathlib
import Definitions.hex_fc.hex_c9.Def_OAIQ098G387
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397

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
theorem _root_.solution : ∀ k : Fin 16, density0Expr 1 13 k = density0_r1_13 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
