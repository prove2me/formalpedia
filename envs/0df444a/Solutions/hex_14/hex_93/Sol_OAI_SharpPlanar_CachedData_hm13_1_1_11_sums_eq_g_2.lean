-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm13_1_1_11.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:57:21.498742+00:00
-- url     : https://prove2.me/submissions/1922a100-eb9f-4275-885a-1cbe0f244eb5

import Mathlib
import Definitions.hex_37.hex_4a.Def_OAIQ098G816
import Definitions.hex_34.hex_76.Def_OAIQ098G828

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
namespace hm13_1_1_11
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm13_1_1_11
end SharpPlanar.CachedData

end OAI
end
