-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density0_r0_11_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:20:05.165391+00:00
-- url     : https://prove2.me/submissions/9d89ed99-038f-4469-b02c-6a7823ae2cf6

import Mathlib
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
theorem _root_.solution : ∀ k : Fin 16, density0Expr 0 11 k = density0_r0_11 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
