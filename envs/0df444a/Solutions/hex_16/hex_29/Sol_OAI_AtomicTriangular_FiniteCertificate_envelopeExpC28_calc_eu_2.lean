-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.envelopeExpC28_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:28:21.108973+00:00
-- url     : https://prove2.me/submissions/b95005aa-044e-4250-98b6-39bbc2f5d4ba

import Mathlib
import Definitions.hex_7e.hex_ea.Def_OAIQ334E005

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
theorem _root_.solution (j : Fin 31) : (CI.ofReal (((envelopePhase10 j).re.neg).neg.mul (RI.point 28))).exp.re=envelopeExpC28 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
