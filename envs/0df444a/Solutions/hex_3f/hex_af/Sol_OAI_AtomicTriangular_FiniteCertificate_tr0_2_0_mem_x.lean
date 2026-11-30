-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_2_0_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T05:01:01.489235+00:00
-- url     : https://prove2.me/submissions/0d359368-e87c-41db-95c2-8a0608c85a60

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_d0.hex_1d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_0_calc_x
import Theorems.hex_28.hex_1c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_10_calc_x
import Theorems.hex_60.hex_f3.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_11_calc_x
import Theorems.hex_2f.hex_f1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_12_calc_x
import Theorems.hex_99.hex_0e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_13_calc_x
import Theorems.hex_53.hex_4c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_14_calc_x
import Theorems.hex_92.hex_e2.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_15_calc_x
import Theorems.hex_ad.hex_c2.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_16_calc_x
import Theorems.hex_e1.hex_12.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_17_calc_x
import Theorems.hex_f1.hex_b1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_18_calc_x
import Theorems.hex_b9.hex_b5.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_19_calc_x
import Theorems.hex_d3.hex_32.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_1_calc_x
import Theorems.hex_d2.hex_10.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_2_calc_x
import Theorems.hex_80.hex_18.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_3_calc_x
import Theorems.hex_ea.hex_92.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_4_calc_x
import Theorems.hex_72.hex_5e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_5_calc_x
import Theorems.hex_12.hex_8c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_6_calc_x
import Theorems.hex_e0.hex_aa.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_7_calc_x
import Theorems.hex_55.hex_1b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_8_calc_x
import Theorems.hex_ad.hex_01.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows02
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_2_0_20_calc (r : Fin 8) : taylorRowBox 0 2 0 20 r = tr0_2_0_20 r := by
  revert r
  decide +kernel
lemma tr0_2_0_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr0_2_0 l r).Mem (taylorRow 0 (nearNode 2) (nearDisplacement 2 0) l.val r) := by
  have he : taylorRowBox 0 2 0 l r = tr0_2_0 l r := by
    fin_cases l
    · exact tr0_2_0_0_calc_x r
    · exact tr0_2_0_1_calc_x r
    · exact tr0_2_0_2_calc_x r
    · exact tr0_2_0_3_calc_x r
    · exact tr0_2_0_4_calc_x r
    · exact tr0_2_0_5_calc_x r
    · exact tr0_2_0_6_calc_x r
    · exact tr0_2_0_7_calc_x r
    · exact tr0_2_0_8_calc_x r
    · exact tr0_2_0_9_calc_x r
    · exact tr0_2_0_10_calc_x r
    · exact tr0_2_0_11_calc_x r
    · exact tr0_2_0_12_calc_x r
    · exact tr0_2_0_13_calc_x r
    · exact tr0_2_0_14_calc_x r
    · exact tr0_2_0_15_calc_x r
    · exact tr0_2_0_16_calc_x r
    · exact tr0_2_0_17_calc_x r
    · exact tr0_2_0_18_calc_x r
    · exact tr0_2_0_19_calc_x r
    · exact tr0_2_0_20_calc r
  rw [← he]
  exact taylorRowBox_mem_x 0 2 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_2_0_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_2_0_mem_x_oai
