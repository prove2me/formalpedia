-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel87_1_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:13:58.264624+00:00
-- url     : https://prove2.me/submissions/730c28a7-43e7-4e55-8906-68ad1ff2e6d8

import Mathlib
import Definitions.hex_aa.hex_bd.Def_OAIQ098G1451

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel87_1Expr j i k = kernel87_1 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
