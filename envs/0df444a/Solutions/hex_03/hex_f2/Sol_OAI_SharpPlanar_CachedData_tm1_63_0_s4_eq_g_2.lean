-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_63_0.s4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:26:20.300063+00:00
-- url     : https://prove2.me/submissions/4ca03654-e671-4d90-8b3b-d4d69be8b848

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

namespace tm1_63_0
theorem _root_.solution (i : Fin 16) : chunk 4 i = s4 i := by
  revert i; decide
end tm1_63_0

end SharpPlanar.CachedData

end OAI
end
