-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_91_0.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:59:53.179042+00:00
-- url     : https://prove2.me/submissions/ecbc5928-a8a5-4772-a29e-bd6dea9aba3d

import Mathlib
import Definitions.hex_5c.hex_58.Def_OAIQ098G1588
import Definitions.hex_65.hex_c7.Def_OAIQ098G1591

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

namespace tm1_91_0
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end tm1_91_0

end SharpPlanar.CachedData

end OAI
end
