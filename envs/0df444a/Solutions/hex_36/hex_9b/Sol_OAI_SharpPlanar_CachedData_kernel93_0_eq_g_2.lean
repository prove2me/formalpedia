-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel93_0_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:54:20.080917+00:00
-- url     : https://prove2.me/submissions/47057e8d-9a7b-40b7-91f5-aef9bb91cfea

import Mathlib
import Definitions.hex_66.hex_44.Def_OAIQ098G1453
import Definitions.hex_6b.hex_e9.Def_OAIQ098G1454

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel93_0Expr j i k = kernel93_0 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
