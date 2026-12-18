-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.remainderData6_11_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:53:08.14934+00:00
-- url     : https://prove2.me/submissions/0562000e-5c01-48c2-96be-debeab89a0e1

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
theorem _root_.solution (j : Fin 31) : remainderBox 1 1 6 j (taylorNormTable 1 1 j)=remainderData6_11 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
