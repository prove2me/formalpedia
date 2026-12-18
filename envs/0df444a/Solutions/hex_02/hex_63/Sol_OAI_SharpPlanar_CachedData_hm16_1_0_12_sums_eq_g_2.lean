-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm16_1_0_12.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:20:05.218385+00:00
-- url     : https://prove2.me/submissions/64315940-724d-475e-9fbb-e71046cde79c

import Mathlib
import Definitions.hex_31.hex_7f.Def_OAIQ098G877
import Definitions.hex_d1.hex_35.Def_OAIQ098G883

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
namespace hm16_1_0_12
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm16_1_0_12
end SharpPlanar.CachedData

end OAI
end
