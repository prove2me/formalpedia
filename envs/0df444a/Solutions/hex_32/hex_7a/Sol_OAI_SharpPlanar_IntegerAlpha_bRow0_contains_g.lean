-- Prove2me | solution 1 for OAI.SharpPlanar.IntegerAlpha.bRow0_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-07T23:01:17.209696+00:00
-- url     : https://prove2.me/submissions/15d50cd8-9a13-44b4-acc2-65376f9b6cb4

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Theorems.hex_74.hex_bb.Thm_OAI_SharpPlanar_IntegerAlpha_b0_0_contains_g
import Theorems.hex_83.hex_08.Thm_OAI_SharpPlanar_IntegerAlpha_b0_1_contains_g
import Theorems.hex_07.hex_93.Thm_OAI_SharpPlanar_IntegerAlpha_b0_2_contains_g
import Theorems.hex_43.hex_62.Thm_OAI_SharpPlanar_IntegerAlpha_b0_3_contains_g
import Theorems.hex_8c.hex_a5.Thm_OAI_SharpPlanar_IntegerAlpha_b0_4_contains_g
import Theorems.hex_e2.hex_ad.Thm_OAI_SharpPlanar_IntegerAlpha_b0_5_contains_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerAlpha
open IntegerIntervals IntegerBasis
lemma bRow0_contains_g_oai (j : Fin 6) : (bRow0 j).Contains (basisBeta 0 j.val) := by
  fin_cases j
  · exact b0_0_contains_g
  · exact b0_1_contains_g
  · exact b0_2_contains_g
  · exact b0_3_contains_g
  · exact b0_4_contains_g
  · exact b0_5_contains_g
end SharpPlanar.IntegerAlpha

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.IntegerAlpha.bRow0_contains_g_oai := @OAI.SharpPlanar.IntegerAlpha.bRow0_contains_g_oai
