-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_2_0_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:49:22.153136+00:00
-- url     : https://prove2.me/submissions/9b7de262-bec5-4d5f-bb62-f7f3cc741f1a

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023
import Theorems.hex_45.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_eu
import Theorems.hex_21.hex_b9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_0_calc_eu
import Theorems.hex_33.hex_d6.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_10_calc_eu
import Theorems.hex_0b.hex_20.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_11_calc_eu
import Theorems.hex_ca.hex_fc.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_12_calc_eu
import Theorems.hex_05.hex_e9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_13_calc_eu
import Theorems.hex_c4.hex_5c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_14_calc_eu
import Theorems.hex_d3.hex_fc.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_15_calc_eu
import Theorems.hex_7b.hex_e1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_16_calc_eu
import Theorems.hex_34.hex_92.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_17_calc_eu
import Theorems.hex_04.hex_9c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_18_calc_eu
import Theorems.hex_14.hex_b7.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_1_calc_eu
import Theorems.hex_1d.hex_e2.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_2_calc_eu
import Theorems.hex_33.hex_78.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_3_calc_eu
import Theorems.hex_45.hex_aa.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_4_calc_eu
import Theorems.hex_a5.hex_2f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_5_calc_eu
import Theorems.hex_ae.hex_7c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_6_calc_eu
import Theorems.hex_39.hex_b8.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_7_calc_eu
import Theorems.hex_d0.hex_f5.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_8_calc_eu
import Theorems.hex_77.hex_6c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRows12
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr1_2_0_19_calc (r : Fin 8) : taylorRowBox 1 2 0 19 r = tr1_2_0_19 r := by
  revert r
  decide +kernel
lemma tr1_2_0_20_calc (r : Fin 8) : taylorRowBox 1 2 0 20 r = tr1_2_0_20 r := by
  revert r
  decide +kernel
lemma tr1_2_0_mem_eu_oai (l : Fin 21) (r : Fin 8) : (tr1_2_0 l r).Mem (taylorRow 1 (nearNode 2) (nearDisplacement 2 0) l.val r) := by
  have he : taylorRowBox 1 2 0 l r = tr1_2_0 l r := by
    fin_cases l
    · exact tr1_2_0_0_calc_eu r
    · exact tr1_2_0_1_calc_eu r
    · exact tr1_2_0_2_calc_eu r
    · exact tr1_2_0_3_calc_eu r
    · exact tr1_2_0_4_calc_eu r
    · exact tr1_2_0_5_calc_eu r
    · exact tr1_2_0_6_calc_eu r
    · exact tr1_2_0_7_calc_eu r
    · exact tr1_2_0_8_calc_eu r
    · exact tr1_2_0_9_calc_eu r
    · exact tr1_2_0_10_calc_eu r
    · exact tr1_2_0_11_calc_eu r
    · exact tr1_2_0_12_calc_eu r
    · exact tr1_2_0_13_calc_eu r
    · exact tr1_2_0_14_calc_eu r
    · exact tr1_2_0_15_calc_eu r
    · exact tr1_2_0_16_calc_eu r
    · exact tr1_2_0_17_calc_eu r
    · exact tr1_2_0_18_calc_eu r
    · exact tr1_2_0_19_calc r
    · exact tr1_2_0_20_calc r
  rw [← he]
  exact taylorRowBox_mem_eu 1 2 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_2_0_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_2_0_mem_eu_oai
