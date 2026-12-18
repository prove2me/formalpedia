-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel88_0_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:17:17.968088+00:00
-- url     : https://prove2.me/submissions/e8ad5598-a17c-4014-8aab-bee46601e7bb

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel88_0Expr j i k = kernel88_0 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
