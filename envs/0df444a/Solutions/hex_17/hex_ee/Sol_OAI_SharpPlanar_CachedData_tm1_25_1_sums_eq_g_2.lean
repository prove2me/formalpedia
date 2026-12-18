-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_25_1.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:08:20.749164+00:00
-- url     : https://prove2.me/submissions/3c711d37-c090-408f-9a10-b7caaa3be0e6

import Mathlib
import Definitions.hex_9e.hex_49.Def_OAIQ098G1552
import Definitions.hex_6c.hex_f2.Def_OAIQ098G1558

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

namespace tm1_25_1
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm1_25_1

end SharpPlanar.CachedData

end OAI
end
