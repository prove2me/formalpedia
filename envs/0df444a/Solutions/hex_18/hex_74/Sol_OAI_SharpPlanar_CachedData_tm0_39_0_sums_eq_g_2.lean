-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_39_0.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:54:16.094261+00:00
-- url     : https://prove2.me/submissions/7c56dd88-a113-4ca0-a4d9-cdd92e5084dc

import Mathlib
import Definitions.hex_1a.hex_e0.Def_OAIQ098G1513
import Definitions.hex_87.hex_95.Def_OAIQ098G1518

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
namespace tm0_39_0
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm0_39_0

end SharpPlanar.CachedData

end OAI
end
