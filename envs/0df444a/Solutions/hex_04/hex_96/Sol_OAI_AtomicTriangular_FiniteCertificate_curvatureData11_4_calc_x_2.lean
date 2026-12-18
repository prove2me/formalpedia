-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.curvatureData11_4_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:27:39.44976+00:00
-- url     : https://prove2.me/submissions/19ee7a16-3793-4267-a471-8e2fe81b2246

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
theorem _root_.solution (j : Fin 31) : curvatureBox 1 1 4 j=curvatureData11_4 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
