-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm24_1_0_11.s4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:32:36.756848+00:00
-- url     : https://prove2.me/submissions/4bd4277f-d12a-43b0-b5ec-50e4f4bb99d0

import Mathlib
import Definitions.hex_24.hex_5c.Def_OAIQ098G1031
import Definitions.hex_d7.hex_1d.Def_OAIQ098G1049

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
namespace hm24_1_0_11
theorem _root_.solution (i : Fin 16) : chunk 4 i = s4 i := by
  revert i; decide
end hm24_1_0_11
end SharpPlanar.CachedData

end OAI
end
