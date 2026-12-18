-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density0_r4_10_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:29:22.987952+00:00
-- url     : https://prove2.me/submissions/38c7c542-01c4-41c3-98b9-8700c0a1d8f0

import Mathlib
import Definitions.hex_72.hex_07.Def_OAIQ098G390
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
theorem _root_.solution : ∀ k : Fin 16, density0Expr 4 10 k = density0_r4_10 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
