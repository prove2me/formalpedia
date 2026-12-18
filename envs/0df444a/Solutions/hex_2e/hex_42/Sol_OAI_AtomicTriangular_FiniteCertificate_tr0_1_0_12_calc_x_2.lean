-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tr0_1_0_12_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:13:09.042098+00:00
-- url     : https://prove2.me/submissions/9369b7cd-677f-4c4a-896f-c2fe94838eb6

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

theorem _root_.solution (r : Fin 8) : taylorRowBox 0 1 0 12 r = tr0_1_0_12 r := by
  revert r; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
