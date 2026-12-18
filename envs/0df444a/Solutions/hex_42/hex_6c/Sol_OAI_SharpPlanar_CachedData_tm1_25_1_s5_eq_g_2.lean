-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_25_1.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:15:18.250636+00:00
-- url     : https://prove2.me/submissions/715d266e-7d13-449a-8033-4375f8aaec47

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
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end tm1_25_1

end SharpPlanar.CachedData

end OAI
end
