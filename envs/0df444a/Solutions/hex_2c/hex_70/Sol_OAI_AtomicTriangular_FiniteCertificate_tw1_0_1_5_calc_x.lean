-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw1_0_1_5_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T06:43:12.151104+00:00
-- url     : https://prove2.me/submissions/ae707f18-792e-4646-aac7-6fe906b2f543

import Mathlib
import Definitions.hex_e0.hex_6a.Def_OAIQ257X025

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorWave101
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_0_1_5_calc_x_oai (j : Fin 31) : taylorWaveBox 1 0 1 5 j = tw1_0_1_5 j := by
  revert j
  decide +kernel

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw1_0_1_5_calc_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tw1_0_1_5_calc_x_oai
