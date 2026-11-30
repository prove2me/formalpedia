-- Prove2me | solution 1 for OAI.SharpPlanar.IntegerAlpha.aRow4_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-07T22:51:43.443413+00:00
-- url     : https://prove2.me/submissions/c5c0cf60-1f69-4ec1-bf30-bd8afacd7601

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Theorems.hex_89.hex_5e.Thm_OAI_SharpPlanar_IntegerAlpha_a4_0_contains_g
import Theorems.hex_35.hex_b3.Thm_OAI_SharpPlanar_IntegerAlpha_a4_1_contains_g
import Theorems.hex_cf.hex_82.Thm_OAI_SharpPlanar_IntegerAlpha_a4_2_contains_g
import Theorems.hex_b3.hex_8d.Thm_OAI_SharpPlanar_IntegerAlpha_a4_3_contains_g
import Theorems.hex_01.hex_2d.Thm_OAI_SharpPlanar_IntegerAlpha_a4_4_contains_g
import Theorems.hex_ca.hex_6d.Thm_OAI_SharpPlanar_IntegerAlpha_a4_5_contains_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerAlpha
open IntegerIntervals IntegerBasis
lemma aRow4_contains_g_oai (j : Fin 6) : (aRow4 j).Contains (basisAlpha 4 j.val) := by
  fin_cases j
  · exact a4_0_contains_g
  · exact a4_1_contains_g
  · exact a4_2_contains_g
  · exact a4_3_contains_g
  · exact a4_4_contains_g
  · exact a4_5_contains_g
end SharpPlanar.IntegerAlpha

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.IntegerAlpha.aRow4_contains_g_oai := @OAI.SharpPlanar.IntegerAlpha.aRow4_contains_g_oai
