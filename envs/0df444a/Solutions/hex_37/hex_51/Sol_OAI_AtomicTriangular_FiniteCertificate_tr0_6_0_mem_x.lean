-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_6_0_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T05:27:56.361208+00:00
-- url     : https://prove2.me/submissions/d5b0c123-3862-4c65-b373-530931202f49

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_23.hex_0a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_0_calc_x
import Theorems.hex_e1.hex_1c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_10_calc_x
import Theorems.hex_95.hex_1f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_11_calc_x
import Theorems.hex_69.hex_fb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_12_calc_x
import Theorems.hex_4a.hex_3f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_13_calc_x
import Theorems.hex_1a.hex_59.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_14_calc_x
import Theorems.hex_58.hex_f4.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_15_calc_x
import Theorems.hex_fb.hex_4b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_16_calc_x
import Theorems.hex_ee.hex_35.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_17_calc_x
import Theorems.hex_c8.hex_fe.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_18_calc_x
import Theorems.hex_51.hex_72.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_1_calc_x
import Theorems.hex_44.hex_e8.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_2_calc_x
import Theorems.hex_69.hex_56.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_3_calc_x
import Theorems.hex_7f.hex_03.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_4_calc_x
import Theorems.hex_32.hex_fa.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_5_calc_x
import Theorems.hex_1e.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_6_calc_x
import Theorems.hex_90.hex_5f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_7_calc_x
import Theorems.hex_f7.hex_61.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_8_calc_x
import Theorems.hex_28.hex_4e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows06
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_6_0_19_calc (r : Fin 8) : taylorRowBox 0 6 0 19 r = tr0_6_0_19 r := by
  revert r
  decide +kernel
lemma tr0_6_0_20_calc (r : Fin 8) : taylorRowBox 0 6 0 20 r = tr0_6_0_20 r := by
  revert r
  decide +kernel
lemma tr0_6_0_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr0_6_0 l r).Mem (taylorRow 0 (nearNode 6) (nearDisplacement 6 0) l.val r) := by
  have he : taylorRowBox 0 6 0 l r = tr0_6_0 l r := by
    fin_cases l
    · exact tr0_6_0_0_calc_x r
    · exact tr0_6_0_1_calc_x r
    · exact tr0_6_0_2_calc_x r
    · exact tr0_6_0_3_calc_x r
    · exact tr0_6_0_4_calc_x r
    · exact tr0_6_0_5_calc_x r
    · exact tr0_6_0_6_calc_x r
    · exact tr0_6_0_7_calc_x r
    · exact tr0_6_0_8_calc_x r
    · exact tr0_6_0_9_calc_x r
    · exact tr0_6_0_10_calc_x r
    · exact tr0_6_0_11_calc_x r
    · exact tr0_6_0_12_calc_x r
    · exact tr0_6_0_13_calc_x r
    · exact tr0_6_0_14_calc_x r
    · exact tr0_6_0_15_calc_x r
    · exact tr0_6_0_16_calc_x r
    · exact tr0_6_0_17_calc_x r
    · exact tr0_6_0_18_calc_x r
    · exact tr0_6_0_19_calc r
    · exact tr0_6_0_20_calc r
  rw [← he]
  exact taylorRowBox_mem_x 0 6 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_6_0_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_6_0_mem_x_oai
