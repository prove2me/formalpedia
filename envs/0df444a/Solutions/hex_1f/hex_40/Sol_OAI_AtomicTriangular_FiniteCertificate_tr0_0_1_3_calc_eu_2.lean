-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tr0_0_1_3_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:57:54.194735+00:00
-- url     : https://prove2.me/submissions/4c27ef72-191c-406c-8e30-ee7b61d3d27c

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023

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

theorem _root_.solution (r : Fin 8) : taylorRowBox 0 0 1 3 r = tr0_0_1_3 r := by
  revert r; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
