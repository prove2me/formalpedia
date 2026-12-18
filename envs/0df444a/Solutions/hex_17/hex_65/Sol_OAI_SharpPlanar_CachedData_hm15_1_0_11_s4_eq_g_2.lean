-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm15_1_0_11.s4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:17:18.086166+00:00
-- url     : https://prove2.me/submissions/3841c688-deca-4f86-bc62-64721cbe6c67

import Mathlib
import Definitions.hex_ab.hex_48.Def_OAIQ098G846
import Definitions.hex_57.hex_d2.Def_OAIQ098G852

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
namespace hm15_1_0_11
theorem _root_.solution (i : Fin 16) : chunk 4 i = s4 i := by
  revert i; decide
end hm15_1_0_11
end SharpPlanar.CachedData

end OAI
end
