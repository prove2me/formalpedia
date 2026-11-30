-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_4_1_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T05:15:53.375805+00:00
-- url     : https://prove2.me/submissions/d6e4a73d-4d61-48f2-a12c-cc48043290a1

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_af.hex_7d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_0_calc_x
import Theorems.hex_2d.hex_19.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_10_calc_x
import Theorems.hex_49.hex_d3.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_11_calc_x
import Theorems.hex_ec.hex_05.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_12_calc_x
import Theorems.hex_19.hex_da.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_13_calc_x
import Theorems.hex_b0.hex_4d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_14_calc_x
import Theorems.hex_9a.hex_3c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_15_calc_x
import Theorems.hex_94.hex_85.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_16_calc_x
import Theorems.hex_2c.hex_66.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_17_calc_x
import Theorems.hex_a8.hex_04.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_19_calc_x
import Theorems.hex_20.hex_52.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_1_calc_x
import Theorems.hex_6c.hex_ba.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_2_calc_x
import Theorems.hex_98.hex_fe.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_3_calc_x
import Theorems.hex_f0.hex_a0.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_4_calc_x
import Theorems.hex_81.hex_c6.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_5_calc_x
import Theorems.hex_83.hex_97.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_6_calc_x
import Theorems.hex_5e.hex_4c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_7_calc_x
import Theorems.hex_25.hex_6d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_8_calc_x
import Theorems.hex_68.hex_8f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_1_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows04
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_4_1_18_calc (r : Fin 8) : taylorRowBox 0 4 1 18 r = tr0_4_1_18 r := by
  revert r
  decide +kernel
lemma tr0_4_1_20_calc (r : Fin 8) : taylorRowBox 0 4 1 20 r = tr0_4_1_20 r := by
  revert r
  decide +kernel
lemma tr0_4_1_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr0_4_1 l r).Mem (taylorRow 0 (nearNode 4) (nearDisplacement 4 1) l.val r) := by
  have he : taylorRowBox 0 4 1 l r = tr0_4_1 l r := by
    fin_cases l
    · exact tr0_4_1_0_calc_x r
    · exact tr0_4_1_1_calc_x r
    · exact tr0_4_1_2_calc_x r
    · exact tr0_4_1_3_calc_x r
    · exact tr0_4_1_4_calc_x r
    · exact tr0_4_1_5_calc_x r
    · exact tr0_4_1_6_calc_x r
    · exact tr0_4_1_7_calc_x r
    · exact tr0_4_1_8_calc_x r
    · exact tr0_4_1_9_calc_x r
    · exact tr0_4_1_10_calc_x r
    · exact tr0_4_1_11_calc_x r
    · exact tr0_4_1_12_calc_x r
    · exact tr0_4_1_13_calc_x r
    · exact tr0_4_1_14_calc_x r
    · exact tr0_4_1_15_calc_x r
    · exact tr0_4_1_16_calc_x r
    · exact tr0_4_1_17_calc_x r
    · exact tr0_4_1_18_calc r
    · exact tr0_4_1_19_calc_x r
    · exact tr0_4_1_20_calc r
  rw [← he]
  exact taylorRowBox_mem_x 0 4 1 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_4_1_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_4_1_mem_x_oai
