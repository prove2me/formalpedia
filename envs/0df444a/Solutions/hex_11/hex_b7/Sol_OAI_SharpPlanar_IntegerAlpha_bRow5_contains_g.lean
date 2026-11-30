-- Prove2me | solution 1 for OAI.SharpPlanar.IntegerAlpha.bRow5_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-07T23:03:26.629194+00:00
-- url     : https://prove2.me/submissions/7deac01d-0afb-42c6-befe-7e6b190e833e

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Theorems.hex_a5.hex_3c.Thm_OAI_SharpPlanar_IntegerAlpha_b5_0_contains_g
import Theorems.hex_01.hex_42.Thm_OAI_SharpPlanar_IntegerAlpha_b5_1_contains_g
import Theorems.hex_c5.hex_1b.Thm_OAI_SharpPlanar_IntegerAlpha_b5_2_contains_g
import Theorems.hex_f9.hex_43.Thm_OAI_SharpPlanar_IntegerAlpha_b5_3_contains_g
import Theorems.hex_de.hex_e1.Thm_OAI_SharpPlanar_IntegerAlpha_b5_4_contains_g
import Theorems.hex_0e.hex_86.Thm_OAI_SharpPlanar_IntegerAlpha_b5_5_contains_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerAlpha
open IntegerIntervals IntegerBasis
lemma bRow5_contains_g_oai (j : Fin 6) : (bRow5 j).Contains (basisBeta 5 j.val) := by
  fin_cases j
  · exact b5_0_contains_g
  · exact b5_1_contains_g
  · exact b5_2_contains_g
  · exact b5_3_contains_g
  · exact b5_4_contains_g
  · exact b5_5_contains_g
end SharpPlanar.IntegerAlpha

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.IntegerAlpha.bRow5_contains_g_oai := @OAI.SharpPlanar.IntegerAlpha.bRow5_contains_g_oai
