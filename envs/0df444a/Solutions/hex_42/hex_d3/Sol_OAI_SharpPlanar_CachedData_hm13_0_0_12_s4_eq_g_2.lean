-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm13_0_0_12.s4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:00:53.567775+00:00
-- url     : https://prove2.me/submissions/1e4b5cf7-c147-41d6-8250-48284297edee

import Mathlib
import Definitions.hex_53.hex_96.Def_OAIQ098G788
import Definitions.hex_13.hex_33.Def_OAIQ098G813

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
namespace hm13_0_0_12
theorem _root_.solution (i : Fin 16) : chunk 4 i = s4 i := by
  revert i; decide
end hm13_0_0_12
end SharpPlanar.CachedData

end OAI
end
