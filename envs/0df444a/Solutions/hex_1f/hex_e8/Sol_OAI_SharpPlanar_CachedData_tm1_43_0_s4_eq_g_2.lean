-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_43_0.s4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:57:51.141681+00:00
-- url     : https://prove2.me/submissions/86f72265-85f7-4813-9e97-14c10ac91e46

import Mathlib
import Definitions.hex_9e.hex_49.Def_OAIQ098G1552
import Definitions.hex_6a.hex_10.Def_OAIQ098G1567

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

namespace tm1_43_0
theorem _root_.solution (i : Fin 16) : chunk 4 i = s4 i := by
  revert i; decide
end tm1_43_0

end SharpPlanar.CachedData

end OAI
end
