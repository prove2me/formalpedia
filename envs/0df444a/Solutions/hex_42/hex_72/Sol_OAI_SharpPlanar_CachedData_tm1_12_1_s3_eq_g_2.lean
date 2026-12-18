-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_12_1.s3_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:35:40.385565+00:00
-- url     : https://prove2.me/submissions/6488d900-cfc4-4375-bc0c-868e9ff9917a

import Mathlib
import Definitions.hex_7b.hex_27.Def_OAIQ098G1533
import Definitions.hex_e9.hex_fe.Def_OAIQ098G1550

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

namespace tm1_12_1
theorem _root_.solution (i : Fin 16) : chunk 3 i = s3 i := by
  revert i; decide
end tm1_12_1

end SharpPlanar.CachedData

end OAI
end
