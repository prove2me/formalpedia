-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw0_1_6_12_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T22:02:14.714256+00:00
-- url     : https://prove2.me/submissions/ce8b7509-12c6-4b9c-a716-a25e3b5e78b3

import Mathlib
import Definitions.hex_96.hex_c2.Def_OAIQ334E025

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorWave016
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw0_1_6_12_calc_eu_oai (j : Fin 31) : taylorWaveBox 0 1 6 12 j = tw0_1_6_12 j := by
  revert j
  decide +kernel

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw0_1_6_12_calc_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tw0_1_6_12_calc_eu_oai
