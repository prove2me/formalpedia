-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_5_1_10_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T13:49:28.041196+00:00
-- url     : https://prove2.me/submissions/e9256f14-6509-4829-8f3a-686f225e1ccd

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRows05
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_5_1_10_calc_eu_oai (r : Fin 8) : taylorRowBox 0 5 1 10 r = tr0_5_1_10 r := by
  revert r
  decide +kernel
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_5_1_10_calc_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_5_1_10_calc_eu_oai
