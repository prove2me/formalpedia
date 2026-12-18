-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.taylorExp1_1_1_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:33:11.250483+00:00
-- url     : https://prove2.me/submissions/055cdcb8-219e-4e31-a0ac-bef5c28d2f85

import Mathlib
import Definitions.hex_01.hex_03.Def_OAIQ257X020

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
open Construction AtomicTriangular.Interval Complex
theorem _root_.solution (j : Fin 31) : ((taylorPhase1_1 j).mul (CI.point 1)).exp = taylorExp1_1_1 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
