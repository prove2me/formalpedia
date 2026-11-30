-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_2_0_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T05:46:50.475204+00:00
-- url     : https://prove2.me/submissions/aa0951ff-5620-47f7-af95-489ad32bebd0

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_96.hex_b8.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_0_calc_x
import Theorems.hex_a0.hex_52.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_10_calc_x
import Theorems.hex_b8.hex_f0.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_11_calc_x
import Theorems.hex_07.hex_d9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_12_calc_x
import Theorems.hex_33.hex_20.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_13_calc_x
import Theorems.hex_b1.hex_d0.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_14_calc_x
import Theorems.hex_43.hex_1c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_15_calc_x
import Theorems.hex_e8.hex_40.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_16_calc_x
import Theorems.hex_d0.hex_75.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_17_calc_x
import Theorems.hex_43.hex_4a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_18_calc_x
import Theorems.hex_ce.hex_be.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_1_calc_x
import Theorems.hex_c0.hex_6f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_2_calc_x
import Theorems.hex_68.hex_72.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_3_calc_x
import Theorems.hex_51.hex_bd.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_4_calc_x
import Theorems.hex_50.hex_e1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_5_calc_x
import Theorems.hex_2b.hex_20.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_6_calc_x
import Theorems.hex_ec.hex_17.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_7_calc_x
import Theorems.hex_36.hex_38.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_8_calc_x
import Theorems.hex_47.hex_84.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_0_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows12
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
lemma tr1_2_0_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr1_2_0 l r).Mem (taylorRow 1 (nearNode 2) (nearDisplacement 2 0) l.val r) := by
  have he : taylorRowBox 1 2 0 l r = tr1_2_0 l r := by
    fin_cases l
    · exact tr1_2_0_0_calc_x r
    · exact tr1_2_0_1_calc_x r
    · exact tr1_2_0_2_calc_x r
    · exact tr1_2_0_3_calc_x r
    · exact tr1_2_0_4_calc_x r
    · exact tr1_2_0_5_calc_x r
    · exact tr1_2_0_6_calc_x r
    · exact tr1_2_0_7_calc_x r
    · exact tr1_2_0_8_calc_x r
    · exact tr1_2_0_9_calc_x r
    · exact tr1_2_0_10_calc_x r
    · exact tr1_2_0_11_calc_x r
    · exact tr1_2_0_12_calc_x r
    · exact tr1_2_0_13_calc_x r
    · exact tr1_2_0_14_calc_x r
    · exact tr1_2_0_15_calc_x r
    · exact tr1_2_0_16_calc_x r
    · exact tr1_2_0_17_calc_x r
    · exact tr1_2_0_18_calc_x r
    · exact tr1_2_0_19_calc r
    · exact tr1_2_0_20_calc r
  rw [← he]
  exact taylorRowBox_mem_x 1 2 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_2_0_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_2_0_mem_x_oai
