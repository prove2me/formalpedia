-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel96_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:08:20.755199+00:00
-- url     : https://prove2.me/submissions/125770b1-3d51-47ce-b91b-8f13aa195a4a

import Mathlib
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
theorem _root_.solution (i k : Fin 16) : kernel96_0Expr 5 i k = kernel96_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
