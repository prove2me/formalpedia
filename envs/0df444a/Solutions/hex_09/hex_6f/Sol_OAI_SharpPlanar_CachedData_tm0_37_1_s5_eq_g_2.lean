-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_37_1.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:04:06.960239+00:00
-- url     : https://prove2.me/submissions/641f9459-4b08-4f21-91e9-4f7f985ef8a4

import Mathlib
import Definitions.hex_1a.hex_e0.Def_OAIQ098G1513
import Definitions.hex_8a.hex_72.Def_OAIQ098G1516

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

namespace tm0_37_1
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end tm0_37_1

end SharpPlanar.CachedData

end OAI
end
