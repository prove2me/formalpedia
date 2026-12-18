-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm19_1_1_12.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:59:53.691011+00:00
-- url     : https://prove2.me/submissions/b5cd74d5-b932-498f-b592-176d3cc77b4d

import Mathlib
import Definitions.hex_6d.hex_ac.Def_OAIQ098G922
import Definitions.hex_c4.hex_84.Def_OAIQ098G923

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
namespace hm19_1_1_12
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm19_1_1_12
end SharpPlanar.CachedData

end OAI
end
