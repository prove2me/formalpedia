-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_1_5_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:59:53.751938+00:00
-- url     : https://prove2.me/submissions/7b1fdaff-eabd-4df4-a6c4-5c72f7c8e88f

import Mathlib
import Definitions.hex_e0.hex_6a.Def_OAIQ257X025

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
theorem _root_.solution (j : Fin 31) : taylorWaveBox 0 0 1 5 j = tw0_0_1_5 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
