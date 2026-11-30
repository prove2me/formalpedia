-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw1_1_0_17_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T22:14:58.397206+00:00
-- url     : https://prove2.me/submissions/2393a9d9-8de1-4038-beee-cd97a6a84b4a

import Mathlib
import Definitions.hex_96.hex_c2.Def_OAIQ334E025

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorWave110
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_1_0_17_calc_eu_oai (j : Fin 31) : taylorWaveBox 1 1 0 17 j = tw1_1_0_17 j := by
  revert j
  decide +kernel

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw1_1_0_17_calc_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tw1_1_0_17_calc_eu_oai
