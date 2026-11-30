-- Prove2me | solution 1 for OAI.SharpPlanar.IntegerAlpha.aRow5_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-07T22:51:44.436503+00:00
-- url     : https://prove2.me/submissions/088e45b1-cf60-4ca8-a61f-998a54d37786

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Theorems.hex_ea.hex_fa.Thm_OAI_SharpPlanar_IntegerAlpha_a5_0_contains_g
import Theorems.hex_93.hex_65.Thm_OAI_SharpPlanar_IntegerAlpha_a5_1_contains_g
import Theorems.hex_af.hex_a8.Thm_OAI_SharpPlanar_IntegerAlpha_a5_2_contains_g
import Theorems.hex_c8.hex_cd.Thm_OAI_SharpPlanar_IntegerAlpha_a5_3_contains_g
import Theorems.hex_c3.hex_81.Thm_OAI_SharpPlanar_IntegerAlpha_a5_4_contains_g
import Theorems.hex_55.hex_c4.Thm_OAI_SharpPlanar_IntegerAlpha_a5_5_contains_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerAlpha
open IntegerIntervals IntegerBasis
lemma aRow5_contains_g_oai (j : Fin 6) : (aRow5 j).Contains (basisAlpha 5 j.val) := by
  fin_cases j
  · exact a5_0_contains_g
  · exact a5_1_contains_g
  · exact a5_2_contains_g
  · exact a5_3_contains_g
  · exact a5_4_contains_g
  · exact a5_5_contains_g
end SharpPlanar.IntegerAlpha

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.IntegerAlpha.aRow5_contains_g_oai := @OAI.SharpPlanar.IntegerAlpha.aRow5_contains_g_oai
