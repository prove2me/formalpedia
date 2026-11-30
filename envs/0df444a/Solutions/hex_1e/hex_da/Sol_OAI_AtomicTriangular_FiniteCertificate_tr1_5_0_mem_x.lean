-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_5_0_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T06:06:02.62834+00:00
-- url     : https://prove2.me/submissions/d6f47918-140d-4df7-ba0b-15fa3f5fb461

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_02.hex_ac.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_0_calc_x
import Theorems.hex_a4.hex_6a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_10_calc_x
import Theorems.hex_e6.hex_b9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_11_calc_x
import Theorems.hex_bd.hex_fb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_12_calc_x
import Theorems.hex_74.hex_eb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_13_calc_x
import Theorems.hex_2c.hex_5b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_14_calc_x
import Theorems.hex_5b.hex_7c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_15_calc_x
import Theorems.hex_37.hex_75.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_16_calc_x
import Theorems.hex_65.hex_37.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_17_calc_x
import Theorems.hex_ef.hex_c3.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_18_calc_x
import Theorems.hex_25.hex_5f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_1_calc_x
import Theorems.hex_0e.hex_62.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_2_calc_x
import Theorems.hex_b1.hex_18.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_3_calc_x
import Theorems.hex_98.hex_e9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_4_calc_x
import Theorems.hex_20.hex_fd.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_5_calc_x
import Theorems.hex_21.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_6_calc_x
import Theorems.hex_12.hex_8c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_7_calc_x
import Theorems.hex_50.hex_b5.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_8_calc_x
import Theorems.hex_29.hex_34.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows15
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr1_5_0_19_calc (r : Fin 8) : taylorRowBox 1 5 0 19 r = tr1_5_0_19 r := by
  revert r
  decide +kernel
lemma tr1_5_0_20_calc (r : Fin 8) : taylorRowBox 1 5 0 20 r = tr1_5_0_20 r := by
  revert r
  decide +kernel
lemma tr1_5_0_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr1_5_0 l r).Mem (taylorRow 1 (nearNode 5) (nearDisplacement 5 0) l.val r) := by
  have he : taylorRowBox 1 5 0 l r = tr1_5_0 l r := by
    fin_cases l
    · exact tr1_5_0_0_calc_x r
    · exact tr1_5_0_1_calc_x r
    · exact tr1_5_0_2_calc_x r
    · exact tr1_5_0_3_calc_x r
    · exact tr1_5_0_4_calc_x r
    · exact tr1_5_0_5_calc_x r
    · exact tr1_5_0_6_calc_x r
    · exact tr1_5_0_7_calc_x r
    · exact tr1_5_0_8_calc_x r
    · exact tr1_5_0_9_calc_x r
    · exact tr1_5_0_10_calc_x r
    · exact tr1_5_0_11_calc_x r
    · exact tr1_5_0_12_calc_x r
    · exact tr1_5_0_13_calc_x r
    · exact tr1_5_0_14_calc_x r
    · exact tr1_5_0_15_calc_x r
    · exact tr1_5_0_16_calc_x r
    · exact tr1_5_0_17_calc_x r
    · exact tr1_5_0_18_calc_x r
    · exact tr1_5_0_19_calc r
    · exact tr1_5_0_20_calc r
  rw [← he]
  exact taylorRowBox_mem_x 1 5 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_5_0_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_5_0_mem_x_oai
