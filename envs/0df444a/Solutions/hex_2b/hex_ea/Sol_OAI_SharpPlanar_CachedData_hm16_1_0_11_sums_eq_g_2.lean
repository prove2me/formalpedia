-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm16_1_0_11.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:08:42.799316+00:00
-- url     : https://prove2.me/submissions/2ccfc581-18bb-4daa-becd-b50714f977c6

import Mathlib
import Definitions.hex_31.hex_7f.Def_OAIQ098G877
import Definitions.hex_c2.hex_88.Def_OAIQ098G882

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
namespace hm16_1_0_11
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm16_1_0_11
end SharpPlanar.CachedData

end OAI
end
