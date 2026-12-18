-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_15_1.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:17:18.694073+00:00
-- url     : https://prove2.me/submissions/b30f9e43-3f0e-4ac1-8e7c-fa466cd9ee52

import Mathlib
import Definitions.hex_8d.hex_ef.Def_OAIQ098G1456
import Definitions.hex_68.hex_94.Def_OAIQ098G1502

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

namespace tm0_15_1
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm0_15_1

end SharpPlanar.CachedData

end OAI
end
