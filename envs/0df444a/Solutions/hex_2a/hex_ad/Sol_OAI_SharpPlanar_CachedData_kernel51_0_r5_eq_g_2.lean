-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel51_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:56:26.353784+00:00
-- url     : https://prove2.me/submissions/6f10ca42-37aa-47d6-a60c-e650ffbc168f

import Mathlib
import Definitions.hex_37.hex_d2.Def_OAIQ098G1427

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
theorem _root_.solution (i k : Fin 16) : kernel51_0Expr 5 i k = kernel51_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
