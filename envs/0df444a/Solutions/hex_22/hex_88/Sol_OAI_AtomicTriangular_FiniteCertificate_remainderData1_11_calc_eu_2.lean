-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.remainderData1_11_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:26:21.570756+00:00
-- url     : https://prove2.me/submissions/993aaf13-4545-42f9-8327-db463d92ae68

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
theorem _root_.solution (j : Fin 31) : remainderBox 1 1 1 j (taylorNormTable 1 1 j)=remainderData1_11 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
