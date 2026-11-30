-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_6_1_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T06:18:19.355438+00:00
-- url     : https://prove2.me/submissions/cf013c24-beeb-4082-a063-660d8bbec0a9

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_e2.hex_8b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_0_calc_x
import Theorems.hex_1b.hex_19.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_10_calc_x
import Theorems.hex_c4.hex_19.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_11_calc_x
import Theorems.hex_75.hex_db.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_12_calc_x
import Theorems.hex_f6.hex_6f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_13_calc_x
import Theorems.hex_f2.hex_af.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_14_calc_x
import Theorems.hex_56.hex_ea.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_15_calc_x
import Theorems.hex_ef.hex_89.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_16_calc_x
import Theorems.hex_0b.hex_c8.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_18_calc_x
import Theorems.hex_e7.hex_76.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_1_calc_x
import Theorems.hex_ca.hex_1a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_20_calc_x
import Theorems.hex_b8.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_2_calc_x
import Theorems.hex_ea.hex_38.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_3_calc_x
import Theorems.hex_50.hex_9d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_4_calc_x
import Theorems.hex_bd.hex_dc.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_5_calc_x
import Theorems.hex_33.hex_0b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_6_calc_x
import Theorems.hex_7e.hex_b6.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_7_calc_x
import Theorems.hex_ee.hex_ed.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_8_calc_x
import Theorems.hex_31.hex_a3.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_6_1_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr1_6_1_17_calc (r : Fin 8) : taylorRowBox 1 6 1 17 r = tr1_6_1_17 r := by
  revert r
  decide +kernel
lemma tr1_6_1_19_calc (r : Fin 8) : taylorRowBox 1 6 1 19 r = tr1_6_1_19 r := by
  revert r
  decide +kernel
lemma tr1_6_1_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr1_6_1 l r).Mem (taylorRow 1 (nearNode 6) (nearDisplacement 6 1) l.val r) := by
  have he : taylorRowBox 1 6 1 l r = tr1_6_1 l r := by
    fin_cases l
    · exact tr1_6_1_0_calc_x r
    · exact tr1_6_1_1_calc_x r
    · exact tr1_6_1_2_calc_x r
    · exact tr1_6_1_3_calc_x r
    · exact tr1_6_1_4_calc_x r
    · exact tr1_6_1_5_calc_x r
    · exact tr1_6_1_6_calc_x r
    · exact tr1_6_1_7_calc_x r
    · exact tr1_6_1_8_calc_x r
    · exact tr1_6_1_9_calc_x r
    · exact tr1_6_1_10_calc_x r
    · exact tr1_6_1_11_calc_x r
    · exact tr1_6_1_12_calc_x r
    · exact tr1_6_1_13_calc_x r
    · exact tr1_6_1_14_calc_x r
    · exact tr1_6_1_15_calc_x r
    · exact tr1_6_1_16_calc_x r
    · exact tr1_6_1_17_calc r
    · exact tr1_6_1_18_calc_x r
    · exact tr1_6_1_19_calc r
    · exact tr1_6_1_20_calc_x r
  rw [← he]
  exact taylorRowBox_mem_x 1 6 1 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_6_1_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_6_1_mem_x_oai
