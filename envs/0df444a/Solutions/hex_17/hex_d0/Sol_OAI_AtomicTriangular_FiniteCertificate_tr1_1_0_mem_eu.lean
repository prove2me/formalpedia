-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_1_0_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:48:49.376907+00:00
-- url     : https://prove2.me/submissions/d2d67e0d-f8fe-4374-b00e-428ee6f344cc

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023
import Theorems.hex_45.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_eu
import Theorems.hex_98.hex_be.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_0_calc_eu
import Theorems.hex_32.hex_ea.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_10_calc_eu
import Theorems.hex_f1.hex_59.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_11_calc_eu
import Theorems.hex_b7.hex_84.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_12_calc_eu
import Theorems.hex_b5.hex_f4.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_13_calc_eu
import Theorems.hex_e2.hex_38.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_14_calc_eu
import Theorems.hex_bf.hex_25.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_15_calc_eu
import Theorems.hex_6e.hex_24.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_16_calc_eu
import Theorems.hex_9e.hex_54.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_19_calc_eu
import Theorems.hex_fd.hex_40.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_1_calc_eu
import Theorems.hex_26.hex_e7.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_20_calc_eu
import Theorems.hex_be.hex_ae.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_2_calc_eu
import Theorems.hex_ed.hex_8b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_3_calc_eu
import Theorems.hex_2c.hex_8e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_4_calc_eu
import Theorems.hex_19.hex_6a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_5_calc_eu
import Theorems.hex_11.hex_76.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_6_calc_eu
import Theorems.hex_fe.hex_37.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_7_calc_eu
import Theorems.hex_7e.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_8_calc_eu
import Theorems.hex_1d.hex_e1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRows11
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr1_1_0_17_calc (r : Fin 8) : taylorRowBox 1 1 0 17 r = tr1_1_0_17 r := by
  revert r
  decide +kernel
lemma tr1_1_0_18_calc (r : Fin 8) : taylorRowBox 1 1 0 18 r = tr1_1_0_18 r := by
  revert r
  decide +kernel
lemma tr1_1_0_mem_eu_oai (l : Fin 21) (r : Fin 8) : (tr1_1_0 l r).Mem (taylorRow 1 (nearNode 1) (nearDisplacement 1 0) l.val r) := by
  have he : taylorRowBox 1 1 0 l r = tr1_1_0 l r := by
    fin_cases l
    · exact tr1_1_0_0_calc_eu r
    · exact tr1_1_0_1_calc_eu r
    · exact tr1_1_0_2_calc_eu r
    · exact tr1_1_0_3_calc_eu r
    · exact tr1_1_0_4_calc_eu r
    · exact tr1_1_0_5_calc_eu r
    · exact tr1_1_0_6_calc_eu r
    · exact tr1_1_0_7_calc_eu r
    · exact tr1_1_0_8_calc_eu r
    · exact tr1_1_0_9_calc_eu r
    · exact tr1_1_0_10_calc_eu r
    · exact tr1_1_0_11_calc_eu r
    · exact tr1_1_0_12_calc_eu r
    · exact tr1_1_0_13_calc_eu r
    · exact tr1_1_0_14_calc_eu r
    · exact tr1_1_0_15_calc_eu r
    · exact tr1_1_0_16_calc_eu r
    · exact tr1_1_0_17_calc r
    · exact tr1_1_0_18_calc r
    · exact tr1_1_0_19_calc_eu r
    · exact tr1_1_0_20_calc_eu r
  rw [← he]
  exact taylorRowBox_mem_eu 1 1 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_1_0_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_1_0_mem_eu_oai
