-- Prove2me | solution 1 for OAI.SharpPlanar.IntegerAlpha.aTable_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-07T22:53:17.652108+00:00
-- url     : https://prove2.me/submissions/a50e2ce2-c3a3-4bff-9cc8-61b7b1e872ce

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Theorems.hex_45.hex_4a.Thm_OAI_SharpPlanar_IntegerAlpha_aRow0_contains_g
import Theorems.hex_39.hex_87.Thm_OAI_SharpPlanar_IntegerAlpha_aRow10_contains_g
import Theorems.hex_37.hex_36.Thm_OAI_SharpPlanar_IntegerAlpha_aRow11_contains_g
import Theorems.hex_45.hex_ff.Thm_OAI_SharpPlanar_IntegerAlpha_aRow1_contains_g
import Theorems.hex_b0.hex_49.Thm_OAI_SharpPlanar_IntegerAlpha_aRow2_contains_g
import Theorems.hex_7b.hex_d0.Thm_OAI_SharpPlanar_IntegerAlpha_aRow3_contains_g
import Theorems.hex_32.hex_7b.Thm_OAI_SharpPlanar_IntegerAlpha_aRow4_contains_g
import Theorems.hex_16.hex_ba.Thm_OAI_SharpPlanar_IntegerAlpha_aRow5_contains_g
import Theorems.hex_dc.hex_c0.Thm_OAI_SharpPlanar_IntegerAlpha_aRow6_contains_g
import Theorems.hex_c1.hex_cb.Thm_OAI_SharpPlanar_IntegerAlpha_aRow7_contains_g
import Theorems.hex_9c.hex_52.Thm_OAI_SharpPlanar_IntegerAlpha_aRow8_contains_g
import Theorems.hex_e2.hex_46.Thm_OAI_SharpPlanar_IntegerAlpha_aRow9_contains_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerAlpha
open IntegerIntervals IntegerBasis
lemma aTable_contains_g_oai (n : Fin 12) (j : Fin 6) : (aTable n j).Contains (basisAlpha n.val j.val) := by
  fin_cases n
  · exact aRow0_contains_g j
  · exact aRow1_contains_g j
  · exact aRow2_contains_g j
  · exact aRow3_contains_g j
  · exact aRow4_contains_g j
  · exact aRow5_contains_g j
  · exact aRow6_contains_g j
  · exact aRow7_contains_g j
  · exact aRow8_contains_g j
  · exact aRow9_contains_g j
  · exact aRow10_contains_g j
  · exact aRow11_contains_g j
end SharpPlanar.IntegerAlpha

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.IntegerAlpha.aTable_contains_g_oai := @OAI.SharpPlanar.IntegerAlpha.aTable_contains_g_oai
