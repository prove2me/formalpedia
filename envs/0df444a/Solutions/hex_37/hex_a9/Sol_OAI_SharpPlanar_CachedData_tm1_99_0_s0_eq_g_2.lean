-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_99_0.s0_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:00:53.566888+00:00
-- url     : https://prove2.me/submissions/c22c5ab7-b812-4c5d-980d-2cd0fae72219

import Mathlib
import Definitions.hex_5c.hex_58.Def_OAIQ098G1588
import Definitions.hex_3a.hex_e7.Def_OAIQ098G1594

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

namespace tm1_99_0
theorem _root_.solution (i : Fin 16) : chunk 0 i = s0 i := by
  revert i; decide
end tm1_99_0

end SharpPlanar.CachedData

end OAI
end
