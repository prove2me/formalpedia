-- Prove2me | solution 1 for OAI.SharpPlanar.IntegerAlpha.aTable_contains_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-06T17:00:08.437196+00:00
-- url     : https://prove2.me/submissions/c8c2bfb8-d420-4895-8b36-4c9cf38ebbf8

import Mathlib
import Definitions.hex_c6.hex_d4.Def_OAIQ098E031
import Theorems.hex_e1.hex_f0.Thm_OAI_SharpPlanar_IntegerAlpha_a0_0_contains_e
import Theorems.hex_89.hex_72.Thm_OAI_SharpPlanar_IntegerAlpha_a0_1_contains_e
import Theorems.hex_2c.hex_7e.Thm_OAI_SharpPlanar_IntegerAlpha_a0_2_contains_e
import Theorems.hex_e8.hex_f8.Thm_OAI_SharpPlanar_IntegerAlpha_a0_3_contains_e
import Theorems.hex_04.hex_c2.Thm_OAI_SharpPlanar_IntegerAlpha_a0_4_contains_e
import Theorems.hex_3d.hex_33.Thm_OAI_SharpPlanar_IntegerAlpha_a0_5_contains_e
import Theorems.hex_0a.hex_8e.Thm_OAI_SharpPlanar_IntegerAlpha_a10_0_contains_e
import Theorems.hex_e3.hex_8e.Thm_OAI_SharpPlanar_IntegerAlpha_a10_1_contains_e
import Theorems.hex_7c.hex_76.Thm_OAI_SharpPlanar_IntegerAlpha_a10_2_contains_e
import Theorems.hex_21.hex_f9.Thm_OAI_SharpPlanar_IntegerAlpha_a10_3_contains_e
import Theorems.hex_62.hex_f9.Thm_OAI_SharpPlanar_IntegerAlpha_a10_4_contains_e
import Theorems.hex_7a.hex_76.Thm_OAI_SharpPlanar_IntegerAlpha_a10_5_contains_e
import Theorems.hex_e0.hex_71.Thm_OAI_SharpPlanar_IntegerAlpha_a11_0_contains_e
import Theorems.hex_a4.hex_37.Thm_OAI_SharpPlanar_IntegerAlpha_a11_1_contains_e
import Theorems.hex_e8.hex_4f.Thm_OAI_SharpPlanar_IntegerAlpha_a11_2_contains_e
import Theorems.hex_0f.hex_46.Thm_OAI_SharpPlanar_IntegerAlpha_a11_3_contains_e
import Theorems.hex_40.hex_8c.Thm_OAI_SharpPlanar_IntegerAlpha_a11_4_contains_e
import Theorems.hex_54.hex_d4.Thm_OAI_SharpPlanar_IntegerAlpha_a11_5_contains_e
import Theorems.hex_34.hex_38.Thm_OAI_SharpPlanar_IntegerAlpha_a1_0_contains_e
import Theorems.hex_6f.hex_c8.Thm_OAI_SharpPlanar_IntegerAlpha_a1_1_contains_e
import Theorems.hex_09.hex_e1.Thm_OAI_SharpPlanar_IntegerAlpha_a1_2_contains_e
import Theorems.hex_29.hex_8e.Thm_OAI_SharpPlanar_IntegerAlpha_a1_3_contains_e
import Theorems.hex_c5.hex_0f.Thm_OAI_SharpPlanar_IntegerAlpha_a1_4_contains_e
import Theorems.hex_57.hex_aa.Thm_OAI_SharpPlanar_IntegerAlpha_a1_5_contains_e
import Theorems.hex_f4.hex_01.Thm_OAI_SharpPlanar_IntegerAlpha_a2_0_contains_e
import Theorems.hex_a9.hex_da.Thm_OAI_SharpPlanar_IntegerAlpha_a2_1_contains_e
import Theorems.hex_53.hex_de.Thm_OAI_SharpPlanar_IntegerAlpha_a2_2_contains_e
import Theorems.hex_89.hex_c3.Thm_OAI_SharpPlanar_IntegerAlpha_a2_3_contains_e
import Theorems.hex_10.hex_d6.Thm_OAI_SharpPlanar_IntegerAlpha_a2_4_contains_e
import Theorems.hex_01.hex_3b.Thm_OAI_SharpPlanar_IntegerAlpha_a2_5_contains_e
import Theorems.hex_4f.hex_e3.Thm_OAI_SharpPlanar_IntegerAlpha_a3_0_contains_e
import Theorems.hex_83.hex_7a.Thm_OAI_SharpPlanar_IntegerAlpha_a3_1_contains_e
import Theorems.hex_ac.hex_65.Thm_OAI_SharpPlanar_IntegerAlpha_a3_2_contains_e
import Theorems.hex_22.hex_0f.Thm_OAI_SharpPlanar_IntegerAlpha_a3_3_contains_e
import Theorems.hex_d4.hex_aa.Thm_OAI_SharpPlanar_IntegerAlpha_a3_4_contains_e
import Theorems.hex_f9.hex_4b.Thm_OAI_SharpPlanar_IntegerAlpha_a3_5_contains_e
import Theorems.hex_7e.hex_e3.Thm_OAI_SharpPlanar_IntegerAlpha_a4_0_contains_e
import Theorems.hex_b0.hex_20.Thm_OAI_SharpPlanar_IntegerAlpha_a4_1_contains_e
import Theorems.hex_6b.hex_e3.Thm_OAI_SharpPlanar_IntegerAlpha_a4_2_contains_e
import Theorems.hex_4f.hex_ea.Thm_OAI_SharpPlanar_IntegerAlpha_a4_3_contains_e
import Theorems.hex_de.hex_08.Thm_OAI_SharpPlanar_IntegerAlpha_a4_4_contains_e
import Theorems.hex_ee.hex_22.Thm_OAI_SharpPlanar_IntegerAlpha_a4_5_contains_e
import Theorems.hex_45.hex_36.Thm_OAI_SharpPlanar_IntegerAlpha_a5_0_contains_e
import Theorems.hex_d1.hex_ae.Thm_OAI_SharpPlanar_IntegerAlpha_a5_1_contains_e
import Theorems.hex_93.hex_f2.Thm_OAI_SharpPlanar_IntegerAlpha_a5_2_contains_e
import Theorems.hex_a1.hex_83.Thm_OAI_SharpPlanar_IntegerAlpha_a5_3_contains_e
import Theorems.hex_f2.hex_3f.Thm_OAI_SharpPlanar_IntegerAlpha_a5_4_contains_e
import Theorems.hex_d6.hex_34.Thm_OAI_SharpPlanar_IntegerAlpha_a5_5_contains_e
import Theorems.hex_97.hex_22.Thm_OAI_SharpPlanar_IntegerAlpha_a6_0_contains_e
import Theorems.hex_11.hex_99.Thm_OAI_SharpPlanar_IntegerAlpha_a6_1_contains_e
import Theorems.hex_09.hex_41.Thm_OAI_SharpPlanar_IntegerAlpha_a6_2_contains_e
import Theorems.hex_14.hex_37.Thm_OAI_SharpPlanar_IntegerAlpha_a6_3_contains_e
import Theorems.hex_30.hex_f2.Thm_OAI_SharpPlanar_IntegerAlpha_a6_4_contains_e
import Theorems.hex_a4.hex_3b.Thm_OAI_SharpPlanar_IntegerAlpha_a6_5_contains_e
import Theorems.hex_f2.hex_c3.Thm_OAI_SharpPlanar_IntegerAlpha_a7_0_contains_e
import Theorems.hex_d8.hex_a1.Thm_OAI_SharpPlanar_IntegerAlpha_a7_1_contains_e
import Theorems.hex_e2.hex_5d.Thm_OAI_SharpPlanar_IntegerAlpha_a7_2_contains_e
import Theorems.hex_4e.hex_4e.Thm_OAI_SharpPlanar_IntegerAlpha_a7_3_contains_e
import Theorems.hex_99.hex_dd.Thm_OAI_SharpPlanar_IntegerAlpha_a7_4_contains_e
import Theorems.hex_b8.hex_61.Thm_OAI_SharpPlanar_IntegerAlpha_a7_5_contains_e
import Theorems.hex_6c.hex_da.Thm_OAI_SharpPlanar_IntegerAlpha_a8_0_contains_e
import Theorems.hex_fc.hex_c6.Thm_OAI_SharpPlanar_IntegerAlpha_a8_1_contains_e
import Theorems.hex_a5.hex_14.Thm_OAI_SharpPlanar_IntegerAlpha_a8_2_contains_e
import Theorems.hex_d6.hex_18.Thm_OAI_SharpPlanar_IntegerAlpha_a8_3_contains_e
import Theorems.hex_3b.hex_2e.Thm_OAI_SharpPlanar_IntegerAlpha_a8_4_contains_e
import Theorems.hex_2c.hex_f6.Thm_OAI_SharpPlanar_IntegerAlpha_a8_5_contains_e
import Theorems.hex_0c.hex_49.Thm_OAI_SharpPlanar_IntegerAlpha_a9_0_contains_e
import Theorems.hex_a2.hex_ff.Thm_OAI_SharpPlanar_IntegerAlpha_a9_1_contains_e
import Theorems.hex_cd.hex_4b.Thm_OAI_SharpPlanar_IntegerAlpha_a9_2_contains_e
import Theorems.hex_e2.hex_ef.Thm_OAI_SharpPlanar_IntegerAlpha_a9_3_contains_e
import Theorems.hex_5f.hex_bb.Thm_OAI_SharpPlanar_IntegerAlpha_a9_4_contains_e
import Theorems.hex_9e.hex_08.Thm_OAI_SharpPlanar_IntegerAlpha_a9_5_contains_e

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerAlpha
open IntegerIntervals IntegerBasis
lemma aRow0_contains (j : Fin 6) : (aRow0 j).Contains (basisAlpha 0 j.val) := by
  fin_cases j
  · exact a0_0_contains_e
  · exact a0_1_contains_e
  · exact a0_2_contains_e
  · exact a0_3_contains_e
  · exact a0_4_contains_e
  · exact a0_5_contains_e
lemma aRow1_contains (j : Fin 6) : (aRow1 j).Contains (basisAlpha 1 j.val) := by
  fin_cases j
  · exact a1_0_contains_e
  · exact a1_1_contains_e
  · exact a1_2_contains_e
  · exact a1_3_contains_e
  · exact a1_4_contains_e
  · exact a1_5_contains_e
lemma aRow2_contains (j : Fin 6) : (aRow2 j).Contains (basisAlpha 2 j.val) := by
  fin_cases j
  · exact a2_0_contains_e
  · exact a2_1_contains_e
  · exact a2_2_contains_e
  · exact a2_3_contains_e
  · exact a2_4_contains_e
  · exact a2_5_contains_e
lemma aRow3_contains (j : Fin 6) : (aRow3 j).Contains (basisAlpha 3 j.val) := by
  fin_cases j
  · exact a3_0_contains_e
  · exact a3_1_contains_e
  · exact a3_2_contains_e
  · exact a3_3_contains_e
  · exact a3_4_contains_e
  · exact a3_5_contains_e
lemma aRow4_contains (j : Fin 6) : (aRow4 j).Contains (basisAlpha 4 j.val) := by
  fin_cases j
  · exact a4_0_contains_e
  · exact a4_1_contains_e
  · exact a4_2_contains_e
  · exact a4_3_contains_e
  · exact a4_4_contains_e
  · exact a4_5_contains_e
lemma aRow5_contains (j : Fin 6) : (aRow5 j).Contains (basisAlpha 5 j.val) := by
  fin_cases j
  · exact a5_0_contains_e
  · exact a5_1_contains_e
  · exact a5_2_contains_e
  · exact a5_3_contains_e
  · exact a5_4_contains_e
  · exact a5_5_contains_e
lemma aRow6_contains (j : Fin 6) : (aRow6 j).Contains (basisAlpha 6 j.val) := by
  fin_cases j
  · exact a6_0_contains_e
  · exact a6_1_contains_e
  · exact a6_2_contains_e
  · exact a6_3_contains_e
  · exact a6_4_contains_e
  · exact a6_5_contains_e
lemma aRow7_contains (j : Fin 6) : (aRow7 j).Contains (basisAlpha 7 j.val) := by
  fin_cases j
  · exact a7_0_contains_e
  · exact a7_1_contains_e
  · exact a7_2_contains_e
  · exact a7_3_contains_e
  · exact a7_4_contains_e
  · exact a7_5_contains_e
lemma aRow8_contains (j : Fin 6) : (aRow8 j).Contains (basisAlpha 8 j.val) := by
  fin_cases j
  · exact a8_0_contains_e
  · exact a8_1_contains_e
  · exact a8_2_contains_e
  · exact a8_3_contains_e
  · exact a8_4_contains_e
  · exact a8_5_contains_e
lemma aRow9_contains (j : Fin 6) : (aRow9 j).Contains (basisAlpha 9 j.val) := by
  fin_cases j
  · exact a9_0_contains_e
  · exact a9_1_contains_e
  · exact a9_2_contains_e
  · exact a9_3_contains_e
  · exact a9_4_contains_e
  · exact a9_5_contains_e
lemma aRow10_contains (j : Fin 6) : (aRow10 j).Contains (basisAlpha 10 j.val) := by
  fin_cases j
  · exact a10_0_contains_e
  · exact a10_1_contains_e
  · exact a10_2_contains_e
  · exact a10_3_contains_e
  · exact a10_4_contains_e
  · exact a10_5_contains_e
lemma aRow11_contains (j : Fin 6) : (aRow11 j).Contains (basisAlpha 11 j.val) := by
  fin_cases j
  · exact a11_0_contains_e
  · exact a11_1_contains_e
  · exact a11_2_contains_e
  · exact a11_3_contains_e
  · exact a11_4_contains_e
  · exact a11_5_contains_e
lemma aTable_contains_e_oai (n : Fin 12) (j : Fin 6) : (aTable n j).Contains (basisAlpha n.val j.val) := by
  fin_cases n
  · exact aRow0_contains j
  · exact aRow1_contains j
  · exact aRow2_contains j
  · exact aRow3_contains j
  · exact aRow4_contains j
  · exact aRow5_contains j
  · exact aRow6_contains j
  · exact aRow7_contains j
  · exact aRow8_contains j
  · exact aRow9_contains j
  · exact aRow10_contains j
  · exact aRow11_contains j
end SharpPlanar.IntegerAlpha

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.IntegerAlpha.aTable_contains_e_oai := @OAI.SharpPlanar.IntegerAlpha.aTable_contains_e_oai
