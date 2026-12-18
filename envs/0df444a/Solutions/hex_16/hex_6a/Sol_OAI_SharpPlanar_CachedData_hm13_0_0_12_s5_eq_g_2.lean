-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm13_0_0_12.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:01:11.326562+00:00
-- url     : https://prove2.me/submissions/7cc28375-ce3f-4322-b6de-cc6549c2409d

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
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end hm13_0_0_12
end SharpPlanar.CachedData

end OAI
end
