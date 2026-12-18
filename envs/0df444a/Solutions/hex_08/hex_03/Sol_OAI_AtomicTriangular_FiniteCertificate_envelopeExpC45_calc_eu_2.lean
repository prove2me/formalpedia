-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.envelopeExpC45_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:34:51.305855+00:00
-- url     : https://prove2.me/submissions/8c806527-01cb-4eb3-bd56-63f7ea5dc1a1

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
theorem _root_.solution (j : Fin 31) : (CI.ofReal (((envelopePhase10 j).re.neg).neg.mul (RI.point 45))).exp.re=envelopeExpC45 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
