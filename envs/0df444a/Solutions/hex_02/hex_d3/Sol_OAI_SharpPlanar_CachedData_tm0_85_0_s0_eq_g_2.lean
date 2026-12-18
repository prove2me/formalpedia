-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_85_0.s0_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:34:20.245376+00:00
-- url     : https://prove2.me/submissions/d24ab551-e93e-47a8-93fa-7359e99d5b57

import Mathlib
import Definitions.hex_7b.hex_27.Def_OAIQ098G1533
import Definitions.hex_ea.hex_c6.Def_OAIQ098G1540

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
namespace tm0_85_0
theorem _root_.solution (i : Fin 16) : chunk 0 i = s0 i := by
  revert i; decide
end tm0_85_0

end SharpPlanar.CachedData

end OAI
end
