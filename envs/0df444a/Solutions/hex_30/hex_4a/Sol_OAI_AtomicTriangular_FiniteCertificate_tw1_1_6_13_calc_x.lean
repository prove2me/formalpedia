-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw1_1_6_13_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T07:02:31.903597+00:00
-- url     : https://prove2.me/submissions/33860ea1-bab5-4046-bed6-d671dde8a78a

import Mathlib
import Definitions.hex_e0.hex_6a.Def_OAIQ257X025

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorWave116
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_1_6_13_calc_x_oai (j : Fin 31) : taylorWaveBox 1 1 6 13 j = tw1_1_6_13 j := by
  revert j
  decide +kernel

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw1_1_6_13_calc_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tw1_1_6_13_calc_x_oai
