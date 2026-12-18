-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.remainderData6_10_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:59:25.835867+00:00
-- url     : https://prove2.me/submissions/15a1fa2e-bdc8-4c5c-8e5b-a467bcdbd5e5

import Mathlib
import Definitions.hex_52.hex_b0.Def_OAIQ257X021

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
theorem _root_.solution (j : Fin 31) : remainderBox 1 0 6 j (taylorNormTable 1 0 j)=remainderData6_10 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
