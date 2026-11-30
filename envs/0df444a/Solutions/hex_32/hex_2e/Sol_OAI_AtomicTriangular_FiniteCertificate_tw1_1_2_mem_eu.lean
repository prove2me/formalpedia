-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw1_1_2_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-13T19:21:17.751605+00:00
-- url     : https://prove2.me/submissions/98f15c5c-455a-4142-86b3-634bbe3ce3c3

import Mathlib
import Definitions.hex_37.hex_15.Def_OAIQ334E011
import Definitions.hex_96.hex_c2.Def_OAIQ334E025
import Theorems.hex_ee.hex_b5.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_eu
import Theorems.hex_3c.hex_f8.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_2_0_calc_eu
import Theorems.hex_e1.hex_67.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_2_10_calc_eu
import Theorems.hex_ad.hex_9d.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_2_11_calc_eu
import Theorems.hex_7d.hex_10.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_2_12_calc_eu
import Theorems.hex_21.hex_e3.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_2_13_calc_eu
import Theorems.hex_eb.hex_da.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_2_14_calc_eu
import Theorems.hex_56.hex_2a.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_2_15_calc_eu
import Theorems.hex_01.hex_9d.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_2_16_calc_eu
import Theorems.hex_b7.hex_06.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_2_17_calc_eu
import Theorems.hex_1e.hex_63.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_2_18_calc_eu
import Theorems.hex_e6.hex_39.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_2_19_calc_eu
import Theorems.hex_1a.hex_87.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_2_1_calc_eu
import Theorems.hex_9a.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_2_20_calc_eu
import Theorems.hex_10.hex_49.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_2_2_calc_eu
import Theorems.hex_88.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_2_3_calc_eu
import Theorems.hex_7b.hex_ad.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_2_4_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorWave112
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_1_2_5_calc (j : Fin 31) : taylorWaveBox 1 1 2 5 j = tw1_1_2_5 j := by
  revert j
  decide +kernel
lemma tw1_1_2_6_calc (j : Fin 31) : taylorWaveBox 1 1 2 6 j = tw1_1_2_6 j := by
  revert j
  decide +kernel
lemma tw1_1_2_7_calc (j : Fin 31) : taylorWaveBox 1 1 2 7 j = tw1_1_2_7 j := by
  revert j
  decide +kernel
lemma tw1_1_2_8_calc (j : Fin 31) : taylorWaveBox 1 1 2 8 j = tw1_1_2_8 j := by
  revert j
  decide +kernel
lemma tw1_1_2_9_calc (j : Fin 31) : taylorWaveBox 1 1 2 9 j = tw1_1_2_9 j := by
  revert j
  decide +kernel
lemma tw1_1_2_mem_eu_oai (l : Fin 21) (j : Fin 31) : (tw1_1_2 l j).Mem (taylorWave 1 1 (nearNode 2) l.val (frequency j)) := by
  have he : taylorWaveBox 1 1 2 l j = tw1_1_2 l j := by
    fin_cases l
    · exact tw1_1_2_0_calc_eu j
    · exact tw1_1_2_1_calc_eu j
    · exact tw1_1_2_2_calc_eu j
    · exact tw1_1_2_3_calc_eu j
    · exact tw1_1_2_4_calc_eu j
    · exact tw1_1_2_5_calc j
    · exact tw1_1_2_6_calc j
    · exact tw1_1_2_7_calc j
    · exact tw1_1_2_8_calc j
    · exact tw1_1_2_9_calc j
    · exact tw1_1_2_10_calc_eu j
    · exact tw1_1_2_11_calc_eu j
    · exact tw1_1_2_12_calc_eu j
    · exact tw1_1_2_13_calc_eu j
    · exact tw1_1_2_14_calc_eu j
    · exact tw1_1_2_15_calc_eu j
    · exact tw1_1_2_16_calc_eu j
    · exact tw1_1_2_17_calc_eu j
    · exact tw1_1_2_18_calc_eu j
    · exact tw1_1_2_19_calc_eu j
    · exact tw1_1_2_20_calc_eu j
  rw [← he]
  exact taylorWaveBox_mem_eu 1 1 2 l j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw1_1_2_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tw1_1_2_mem_eu_oai
