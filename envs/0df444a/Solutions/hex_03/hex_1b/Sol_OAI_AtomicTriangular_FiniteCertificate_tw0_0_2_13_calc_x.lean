-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_2_13_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T06:21:47.485115+00:00
-- url     : https://prove2.me/submissions/0ed15a7c-a49a-4f1d-97ee-f34300c49c77

import Mathlib
import Definitions.hex_e0.hex_6a.Def_OAIQ257X025

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorWave002
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw0_0_2_13_calc_x_oai (j : Fin 31) : taylorWaveBox 0 0 2 13 j = tw0_0_2_13 j := by
  revert j
  decide +kernel

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw0_0_2_13_calc_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tw0_0_2_13_calc_x_oai
