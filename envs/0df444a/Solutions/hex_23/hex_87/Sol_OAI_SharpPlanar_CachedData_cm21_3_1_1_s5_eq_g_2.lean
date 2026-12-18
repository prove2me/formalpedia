-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.cm21_3_1_1.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:53:04.578003+00:00
-- url     : https://prove2.me/submissions/cfabadd8-7f32-4907-9c6a-77e223fcdcc8

import Mathlib
import Definitions.hex_17.hex_cb.Def_OAIQ098G128
import Definitions.hex_bc.hex_0c.Def_OAIQ098G129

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
namespace cm21_3_1_1
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end cm21_3_1_1
end SharpPlanar.CachedData

end OAI
end
