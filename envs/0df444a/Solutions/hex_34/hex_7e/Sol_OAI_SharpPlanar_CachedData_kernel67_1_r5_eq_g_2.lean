-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel67_1_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:20:04.399595+00:00
-- url     : https://prove2.me/submissions/17a5d2d4-1133-41a2-a1af-d4f1c05b3102

import Mathlib
import Definitions.hex_fc.hex_1a.Def_OAIQ098G1438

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
theorem _root_.solution (i k : Fin 16) : kernel67_1Expr 5 i k = kernel67_1_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
