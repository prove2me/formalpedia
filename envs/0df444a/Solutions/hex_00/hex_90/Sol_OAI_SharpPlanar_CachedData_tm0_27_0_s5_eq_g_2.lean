-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_27_0.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:02:03.982881+00:00
-- url     : https://prove2.me/submissions/c578fadb-fc29-4f93-810d-013562d178f9

import Mathlib
import Definitions.hex_8d.hex_ef.Def_OAIQ098G1456
import Definitions.hex_a3.hex_49.Def_OAIQ098G1509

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
namespace tm0_27_0
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end tm0_27_0

end SharpPlanar.CachedData

end OAI
end
