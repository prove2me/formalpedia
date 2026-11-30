-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw0_1_6_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T06:39:56.661296+00:00
-- url     : https://prove2.me/submissions/38937817-dd68-46c6-9aee-e5b152153d02

import Mathlib
import Definitions.hex_ad.hex_0d.Def_AtomicGaussian
import Definitions.hex_5e.hex_2d.Def_OAIQ257X011
import Definitions.hex_e0.hex_6a.Def_OAIQ257X025
import Theorems.hex_4e.hex_51.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_x
import Theorems.hex_bd.hex_b2.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_6_0_calc_x
import Theorems.hex_0b.hex_04.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_6_10_calc_x
import Theorems.hex_9f.hex_d4.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_6_11_calc_x
import Theorems.hex_c2.hex_60.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_6_12_calc_x
import Theorems.hex_bb.hex_99.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_6_13_calc_x
import Theorems.hex_a9.hex_55.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_6_14_calc_x
import Theorems.hex_70.hex_46.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_6_15_calc_x
import Theorems.hex_5e.hex_a6.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_6_1_calc_x
import Theorems.hex_15.hex_c2.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_6_2_calc_x
import Theorems.hex_35.hex_9f.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_6_3_calc_x
import Theorems.hex_d5.hex_18.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_6_4_calc_x
import Theorems.hex_9e.hex_65.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_6_5_calc_x
import Theorems.hex_b6.hex_d4.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_6_6_calc_x
import Theorems.hex_e5.hex_38.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_6_7_calc_x
import Theorems.hex_2e.hex_39.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_6_8_calc_x
import Theorems.hex_b4.hex_50.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_6_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorWave016
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw0_1_6_16_calc (j : Fin 31) : taylorWaveBox 0 1 6 16 j = tw0_1_6_16 j := by
  revert j
  decide +kernel
lemma tw0_1_6_17_calc (j : Fin 31) : taylorWaveBox 0 1 6 17 j = tw0_1_6_17 j := by
  revert j
  decide +kernel
lemma tw0_1_6_18_calc (j : Fin 31) : taylorWaveBox 0 1 6 18 j = tw0_1_6_18 j := by
  revert j
  decide +kernel
lemma tw0_1_6_19_calc (j : Fin 31) : taylorWaveBox 0 1 6 19 j = tw0_1_6_19 j := by
  revert j
  decide +kernel
lemma tw0_1_6_20_calc (j : Fin 31) : taylorWaveBox 0 1 6 20 j = tw0_1_6_20 j := by
  revert j
  decide +kernel
lemma tw0_1_6_mem_x_oai (l : Fin 21) (j : Fin 31) : (tw0_1_6 l j).Mem (taylorWave 0 1 (nearNode 6) l.val (frequency j)) := by
  have he : taylorWaveBox 0 1 6 l j = tw0_1_6 l j := by
    fin_cases l
    · exact tw0_1_6_0_calc_x j
    · exact tw0_1_6_1_calc_x j
    · exact tw0_1_6_2_calc_x j
    · exact tw0_1_6_3_calc_x j
    · exact tw0_1_6_4_calc_x j
    · exact tw0_1_6_5_calc_x j
    · exact tw0_1_6_6_calc_x j
    · exact tw0_1_6_7_calc_x j
    · exact tw0_1_6_8_calc_x j
    · exact tw0_1_6_9_calc_x j
    · exact tw0_1_6_10_calc_x j
    · exact tw0_1_6_11_calc_x j
    · exact tw0_1_6_12_calc_x j
    · exact tw0_1_6_13_calc_x j
    · exact tw0_1_6_14_calc_x j
    · exact tw0_1_6_15_calc_x j
    · exact tw0_1_6_16_calc j
    · exact tw0_1_6_17_calc j
    · exact tw0_1_6_18_calc j
    · exact tw0_1_6_19_calc j
    · exact tw0_1_6_20_calc j
  rw [← he]
  exact taylorWaveBox_mem_x 0 1 6 l j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw0_1_6_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tw0_1_6_mem_x_oai
