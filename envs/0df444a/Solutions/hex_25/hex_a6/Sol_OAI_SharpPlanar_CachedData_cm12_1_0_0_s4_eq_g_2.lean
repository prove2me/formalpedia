-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.cm12_1_0_0.s4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:31:07.873572+00:00
-- url     : https://prove2.me/submissions/ddacab77-f787-457b-8ca0-d97ce647f5da

import Mathlib
import Definitions.hex_a3.hex_24.Def_OAIQ098G109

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
namespace cm12_1_0_0
theorem _root_.solution (i : Fin 16) : chunk 4 i = s4 i := by
  revert i; decide
end cm12_1_0_0
end SharpPlanar.CachedData

end OAI
end
