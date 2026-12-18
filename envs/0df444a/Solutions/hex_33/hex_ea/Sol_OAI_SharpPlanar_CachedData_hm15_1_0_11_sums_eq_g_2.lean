-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm15_1_0_11.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:02:04.260023+00:00
-- url     : https://prove2.me/submissions/74de28f9-29ba-45a6-8d69-239789de0911

import Mathlib
import Definitions.hex_ab.hex_48.Def_OAIQ098G846
import Definitions.hex_57.hex_d2.Def_OAIQ098G852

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
namespace hm15_1_0_11
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm15_1_0_11
end SharpPlanar.CachedData

end OAI
end
