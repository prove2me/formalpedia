-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.envelopeExpB19_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:26:21.927674+00:00
-- url     : https://prove2.me/submissions/88c80a86-e4c0-4dbd-91a9-f0753d0a92fb

import Mathlib
import Definitions.hex_f0.hex_c9.Def_OAIQ334E000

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
theorem _root_.solution (j : Fin 31) : (CI.ofReal (((envelopePhase01 j).re.neg).neg.mul (RI.point 19))).exp.re=envelopeExpB19 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
