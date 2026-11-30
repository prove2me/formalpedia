-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_1_0_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T05:42:07.110092+00:00
-- url     : https://prove2.me/submissions/11610035-005b-43d8-a284-6a5a83678f5d

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_64.hex_46.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_0_calc_x
import Theorems.hex_44.hex_f5.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_10_calc_x
import Theorems.hex_c1.hex_5b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_11_calc_x
import Theorems.hex_4a.hex_9d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_12_calc_x
import Theorems.hex_f7.hex_7e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_13_calc_x
import Theorems.hex_55.hex_d2.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_14_calc_x
import Theorems.hex_4e.hex_bc.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_15_calc_x
import Theorems.hex_4a.hex_cc.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_16_calc_x
import Theorems.hex_17.hex_21.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_19_calc_x
import Theorems.hex_4b.hex_09.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_1_calc_x
import Theorems.hex_7b.hex_7e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_20_calc_x
import Theorems.hex_72.hex_3b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_2_calc_x
import Theorems.hex_20.hex_38.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_3_calc_x
import Theorems.hex_41.hex_02.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_4_calc_x
import Theorems.hex_a1.hex_3f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_5_calc_x
import Theorems.hex_f9.hex_6f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_6_calc_x
import Theorems.hex_31.hex_fd.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_7_calc_x
import Theorems.hex_ac.hex_d3.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_8_calc_x
import Theorems.hex_04.hex_80.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_1_0_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows11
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
lemma tr1_1_0_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr1_1_0 l r).Mem (taylorRow 1 (nearNode 1) (nearDisplacement 1 0) l.val r) := by
  have he : taylorRowBox 1 1 0 l r = tr1_1_0 l r := by
    fin_cases l
    · exact tr1_1_0_0_calc_x r
    · exact tr1_1_0_1_calc_x r
    · exact tr1_1_0_2_calc_x r
    · exact tr1_1_0_3_calc_x r
    · exact tr1_1_0_4_calc_x r
    · exact tr1_1_0_5_calc_x r
    · exact tr1_1_0_6_calc_x r
    · exact tr1_1_0_7_calc_x r
    · exact tr1_1_0_8_calc_x r
    · exact tr1_1_0_9_calc_x r
    · exact tr1_1_0_10_calc_x r
    · exact tr1_1_0_11_calc_x r
    · exact tr1_1_0_12_calc_x r
    · exact tr1_1_0_13_calc_x r
    · exact tr1_1_0_14_calc_x r
    · exact tr1_1_0_15_calc_x r
    · exact tr1_1_0_16_calc_x r
    · exact tr1_1_0_17_calc r
    · exact tr1_1_0_18_calc r
    · exact tr1_1_0_19_calc_x r
    · exact tr1_1_0_20_calc_x r
  rw [← he]
  exact taylorRowBox_mem_x 1 1 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_1_0_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_1_0_mem_x_oai
