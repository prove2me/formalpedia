-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_0_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:53:49.131068+00:00
-- url     : https://prove2.me/submissions/17a329b5-04ca-4ced-ad9b-054f532bcc9b

import Mathlib
import Definitions.hex_37.hex_15.Def_OAIQ334E011
import Definitions.hex_96.hex_c2.Def_OAIQ334E025
import Theorems.hex_ee.hex_b5.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_eu
import Theorems.hex_a1.hex_83.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_0_11_calc_eu
import Theorems.hex_44.hex_98.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_0_12_calc_eu
import Theorems.hex_6c.hex_1a.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_0_13_calc_eu
import Theorems.hex_ae.hex_6e.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_0_14_calc_eu
import Theorems.hex_65.hex_db.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_0_15_calc_eu
import Theorems.hex_ca.hex_b7.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_0_1_calc_eu
import Theorems.hex_2b.hex_02.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_0_2_calc_eu
import Theorems.hex_33.hex_00.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_0_3_calc_eu
import Theorems.hex_f0.hex_08.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_0_4_calc_eu
import Theorems.hex_d5.hex_0b.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_0_5_calc_eu
import Theorems.hex_7c.hex_c8.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_0_6_calc_eu
import Theorems.hex_81.hex_4e.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_0_7_calc_eu
import Theorems.hex_0b.hex_b4.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_0_8_calc_eu
import Theorems.hex_17.hex_7e.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_0_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorWave000
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw0_0_0_0_calc (j : Fin 31) : taylorWaveBox 0 0 0 0 j = tw0_0_0_0 j := by
  revert j
  decide +kernel
lemma tw0_0_0_10_calc (j : Fin 31) : taylorWaveBox 0 0 0 10 j = tw0_0_0_10 j := by
  revert j
  decide +kernel
lemma tw0_0_0_16_calc (j : Fin 31) : taylorWaveBox 0 0 0 16 j = tw0_0_0_16 j := by
  revert j
  decide +kernel
lemma tw0_0_0_17_calc (j : Fin 31) : taylorWaveBox 0 0 0 17 j = tw0_0_0_17 j := by
  revert j
  decide +kernel
lemma tw0_0_0_18_calc (j : Fin 31) : taylorWaveBox 0 0 0 18 j = tw0_0_0_18 j := by
  revert j
  decide +kernel
lemma tw0_0_0_19_calc (j : Fin 31) : taylorWaveBox 0 0 0 19 j = tw0_0_0_19 j := by
  revert j
  decide +kernel
lemma tw0_0_0_20_calc (j : Fin 31) : taylorWaveBox 0 0 0 20 j = tw0_0_0_20 j := by
  revert j
  decide +kernel
lemma tw0_0_0_mem_eu_oai (l : Fin 21) (j : Fin 31) : (tw0_0_0 l j).Mem (taylorWave 0 0 (nearNode 0) l.val (frequency j)) := by
  have he : taylorWaveBox 0 0 0 l j = tw0_0_0 l j := by
    fin_cases l
    · exact tw0_0_0_0_calc j
    · exact tw0_0_0_1_calc_eu j
    · exact tw0_0_0_2_calc_eu j
    · exact tw0_0_0_3_calc_eu j
    · exact tw0_0_0_4_calc_eu j
    · exact tw0_0_0_5_calc_eu j
    · exact tw0_0_0_6_calc_eu j
    · exact tw0_0_0_7_calc_eu j
    · exact tw0_0_0_8_calc_eu j
    · exact tw0_0_0_9_calc_eu j
    · exact tw0_0_0_10_calc j
    · exact tw0_0_0_11_calc_eu j
    · exact tw0_0_0_12_calc_eu j
    · exact tw0_0_0_13_calc_eu j
    · exact tw0_0_0_14_calc_eu j
    · exact tw0_0_0_15_calc_eu j
    · exact tw0_0_0_16_calc j
    · exact tw0_0_0_17_calc j
    · exact tw0_0_0_18_calc j
    · exact tw0_0_0_19_calc j
    · exact tw0_0_0_20_calc j
  rw [← he]
  exact taylorWaveBox_mem_eu 0 0 0 l j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw0_0_0_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tw0_0_0_mem_eu_oai
