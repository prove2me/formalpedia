-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density0_r1_11_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:01:11.820708+00:00
-- url     : https://prove2.me/submissions/beff49c5-c6df-4c5e-8e09-63a7fa3e6d69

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
theorem _root_.solution : ∀ k : Fin 16, density0Expr 1 11 k = density0_r1_11 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
