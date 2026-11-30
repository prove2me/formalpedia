-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw1_0_0_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T06:41:51.459198+00:00
-- url     : https://prove2.me/submissions/d381995a-813e-453a-8d67-1aac90ca2176

import Mathlib
import Definitions.hex_ad.hex_0d.Def_AtomicGaussian
import Definitions.hex_5e.hex_2d.Def_OAIQ257X011
import Definitions.hex_e0.hex_6a.Def_OAIQ257X025
import Theorems.hex_4e.hex_51.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_x
import Theorems.hex_9b.hex_f8.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_0_0_calc_x
import Theorems.hex_69.hex_1b.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_0_10_calc_x
import Theorems.hex_bf.hex_ea.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_0_11_calc_x
import Theorems.hex_46.hex_eb.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_0_12_calc_x
import Theorems.hex_bb.hex_d5.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_0_13_calc_x
import Theorems.hex_6a.hex_c1.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_0_14_calc_x
import Theorems.hex_ea.hex_15.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_0_1_calc_x
import Theorems.hex_54.hex_54.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_0_2_calc_x
import Theorems.hex_dd.hex_1a.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_0_3_calc_x
import Theorems.hex_76.hex_54.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_0_4_calc_x
import Theorems.hex_33.hex_a1.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_0_5_calc_x
import Theorems.hex_b6.hex_fe.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_0_6_calc_x
import Theorems.hex_54.hex_db.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_0_7_calc_x
import Theorems.hex_71.hex_16.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_0_8_calc_x
import Theorems.hex_d3.hex_62.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_0_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorWave100
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_0_0_15_calc (j : Fin 31) : taylorWaveBox 1 0 0 15 j = tw1_0_0_15 j := by
  revert j
  decide +kernel
lemma tw1_0_0_16_calc (j : Fin 31) : taylorWaveBox 1 0 0 16 j = tw1_0_0_16 j := by
  revert j
  decide +kernel
lemma tw1_0_0_17_calc (j : Fin 31) : taylorWaveBox 1 0 0 17 j = tw1_0_0_17 j := by
  revert j
  decide +kernel
lemma tw1_0_0_18_calc (j : Fin 31) : taylorWaveBox 1 0 0 18 j = tw1_0_0_18 j := by
  revert j
  decide +kernel
lemma tw1_0_0_19_calc (j : Fin 31) : taylorWaveBox 1 0 0 19 j = tw1_0_0_19 j := by
  revert j
  decide +kernel
lemma tw1_0_0_20_calc (j : Fin 31) : taylorWaveBox 1 0 0 20 j = tw1_0_0_20 j := by
  revert j
  decide +kernel
lemma tw1_0_0_mem_x_oai (l : Fin 21) (j : Fin 31) : (tw1_0_0 l j).Mem (taylorWave 1 0 (nearNode 0) l.val (frequency j)) := by
  have he : taylorWaveBox 1 0 0 l j = tw1_0_0 l j := by
    fin_cases l
    · exact tw1_0_0_0_calc_x j
    · exact tw1_0_0_1_calc_x j
    · exact tw1_0_0_2_calc_x j
    · exact tw1_0_0_3_calc_x j
    · exact tw1_0_0_4_calc_x j
    · exact tw1_0_0_5_calc_x j
    · exact tw1_0_0_6_calc_x j
    · exact tw1_0_0_7_calc_x j
    · exact tw1_0_0_8_calc_x j
    · exact tw1_0_0_9_calc_x j
    · exact tw1_0_0_10_calc_x j
    · exact tw1_0_0_11_calc_x j
    · exact tw1_0_0_12_calc_x j
    · exact tw1_0_0_13_calc_x j
    · exact tw1_0_0_14_calc_x j
    · exact tw1_0_0_15_calc j
    · exact tw1_0_0_16_calc j
    · exact tw1_0_0_17_calc j
    · exact tw1_0_0_18_calc j
    · exact tw1_0_0_19_calc j
    · exact tw1_0_0_20_calc j
  rw [← he]
  exact taylorWaveBox_mem_x 1 0 0 l j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw1_0_0_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tw1_0_0_mem_x_oai
