-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_21_0.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:26:20.306494+00:00
-- url     : https://prove2.me/submissions/75f214a5-977c-4451-8e81-abd1b6304e28

import Mathlib
import Definitions.hex_2e.hex_34.Def_OAIQ098G1505
import Definitions.hex_88.hex_87.Def_OAIQ098G1506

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
namespace tm0_21_0
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm0_21_0

end SharpPlanar.CachedData

end OAI
end
