-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_0_1_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T05:39:48.03901+00:00
-- url     : https://prove2.me/submissions/85929fba-e58d-4ee2-aaef-5650659eec42

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_6b.hex_32.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_0_calc_x
import Theorems.hex_6f.hex_50.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_10_calc_x
import Theorems.hex_95.hex_69.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_11_calc_x
import Theorems.hex_73.hex_6e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_12_calc_x
import Theorems.hex_7f.hex_65.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_13_calc_x
import Theorems.hex_ff.hex_f3.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_14_calc_x
import Theorems.hex_7f.hex_7d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_15_calc_x
import Theorems.hex_ea.hex_36.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_18_calc_x
import Theorems.hex_66.hex_8f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_19_calc_x
import Theorems.hex_f3.hex_be.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_1_calc_x
import Theorems.hex_4b.hex_20.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_20_calc_x
import Theorems.hex_40.hex_47.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_2_calc_x
import Theorems.hex_9a.hex_a8.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_3_calc_x
import Theorems.hex_d0.hex_63.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_4_calc_x
import Theorems.hex_99.hex_61.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_5_calc_x
import Theorems.hex_56.hex_27.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_6_calc_x
import Theorems.hex_7b.hex_90.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_7_calc_x
import Theorems.hex_cb.hex_55.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_8_calc_x
import Theorems.hex_bb.hex_c1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr1_0_1_16_calc (r : Fin 8) : taylorRowBox 1 0 1 16 r = tr1_0_1_16 r := by
  revert r
  decide +kernel
lemma tr1_0_1_17_calc (r : Fin 8) : taylorRowBox 1 0 1 17 r = tr1_0_1_17 r := by
  revert r
  decide +kernel
lemma tr1_0_1_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr1_0_1 l r).Mem (taylorRow 1 (nearNode 0) (nearDisplacement 0 1) l.val r) := by
  have he : taylorRowBox 1 0 1 l r = tr1_0_1 l r := by
    fin_cases l
    · exact tr1_0_1_0_calc_x r
    · exact tr1_0_1_1_calc_x r
    · exact tr1_0_1_2_calc_x r
    · exact tr1_0_1_3_calc_x r
    · exact tr1_0_1_4_calc_x r
    · exact tr1_0_1_5_calc_x r
    · exact tr1_0_1_6_calc_x r
    · exact tr1_0_1_7_calc_x r
    · exact tr1_0_1_8_calc_x r
    · exact tr1_0_1_9_calc_x r
    · exact tr1_0_1_10_calc_x r
    · exact tr1_0_1_11_calc_x r
    · exact tr1_0_1_12_calc_x r
    · exact tr1_0_1_13_calc_x r
    · exact tr1_0_1_14_calc_x r
    · exact tr1_0_1_15_calc_x r
    · exact tr1_0_1_16_calc r
    · exact tr1_0_1_17_calc r
    · exact tr1_0_1_18_calc_x r
    · exact tr1_0_1_19_calc_x r
    · exact tr1_0_1_20_calc_x r
  rw [← he]
  exact taylorRowBox_mem_x 1 0 1 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_0_1_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_0_1_mem_x_oai
