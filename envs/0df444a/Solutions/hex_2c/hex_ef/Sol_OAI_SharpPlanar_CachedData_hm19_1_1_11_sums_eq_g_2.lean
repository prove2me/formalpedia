-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm19_1_1_11.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:00:15.554106+00:00
-- url     : https://prove2.me/submissions/b58f2a60-ea1e-4400-8900-99996a2cb1f3

import Mathlib
import Definitions.hex_3c.hex_4e.Def_OAIQ098G910
import Definitions.hex_59.hex_7d.Def_OAIQ098G921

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
namespace hm19_1_1_11
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm19_1_1_11
end SharpPlanar.CachedData

end OAI
end
