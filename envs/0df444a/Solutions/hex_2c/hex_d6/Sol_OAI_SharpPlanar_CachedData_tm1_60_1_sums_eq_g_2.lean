-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_60_1.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:13:07.748045+00:00
-- url     : https://prove2.me/submissions/21e4eba3-a227-4303-bf20-85517ba8ecc3

import Mathlib
import Definitions.hex_fa.hex_e5.Def_OAIQ098G1570
import Definitions.hex_8f.hex_41.Def_OAIQ098G1578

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

namespace tm1_60_1
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm1_60_1

end SharpPlanar.CachedData

end OAI
end
