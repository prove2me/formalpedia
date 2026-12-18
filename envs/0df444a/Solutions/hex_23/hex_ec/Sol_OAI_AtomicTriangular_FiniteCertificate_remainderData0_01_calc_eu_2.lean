-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.remainderData0_01_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:55:47.867859+00:00
-- url     : https://prove2.me/submissions/aeedf485-2335-42c1-b0f6-19f7bd3bfcab

import Mathlib
import Definitions.hex_66.hex_bb.Def_OAIQ334E021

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
theorem _root_.solution (j : Fin 31) : remainderBox 0 1 0 j (taylorNormTable 0 1 j)=remainderData0_01 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
