-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.transStep_r0_0_eq_e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:09:10.12356+00:00
-- url     : https://prove2.me/submissions/5b17d92f-c5a9-4c3e-8370-4e83d021583f

import Mathlib
import Definitions.hex_c6.hex_d4.Def_OAIQ098E031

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
theorem _root_.solution : ∀ k : Fin 16, transStepExpr 0 0 k = transStep_r0_0 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
