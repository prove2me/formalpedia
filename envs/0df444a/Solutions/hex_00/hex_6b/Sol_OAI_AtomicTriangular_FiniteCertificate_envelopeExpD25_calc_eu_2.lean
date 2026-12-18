-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.envelopeExpD25_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:20:05.811353+00:00
-- url     : https://prove2.me/submissions/4e0dcd04-0edb-4aa3-bf83-6e4307156285

import Mathlib
import Definitions.hex_f7.hex_2a.Def_OAIQ334E004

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
theorem _root_.solution (j : Fin 31) : (CI.ofReal (((envelopePhase00 j).re.neg).neg.mul (RI.point 25))).exp.re=envelopeExpD25 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
