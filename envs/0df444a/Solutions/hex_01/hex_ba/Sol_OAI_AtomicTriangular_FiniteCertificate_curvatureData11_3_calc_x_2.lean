-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.curvatureData11_3_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:20:24.515958+00:00
-- url     : https://prove2.me/submissions/bc48541c-d075-4f3e-a555-bf38b729e34f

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
theorem _root_.solution (j : Fin 31) : curvatureBox 1 1 3 j=curvatureData11_3 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
