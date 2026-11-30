-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_2_0_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:07:03.248984+00:00
-- url     : https://prove2.me/submissions/a04aeb6b-8822-48f9-99cc-7649975a7205

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023
import Theorems.hex_45.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_eu
import Theorems.hex_b0.hex_f1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_0_calc_eu
import Theorems.hex_20.hex_1a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_10_calc_eu
import Theorems.hex_a1.hex_89.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_11_calc_eu
import Theorems.hex_8f.hex_ff.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_12_calc_eu
import Theorems.hex_29.hex_7f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_13_calc_eu
import Theorems.hex_ea.hex_40.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_14_calc_eu
import Theorems.hex_84.hex_e8.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_15_calc_eu
import Theorems.hex_27.hex_35.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_16_calc_eu
import Theorems.hex_b6.hex_19.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_17_calc_eu
import Theorems.hex_fb.hex_ae.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_18_calc_eu
import Theorems.hex_67.hex_21.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_1_calc_eu
import Theorems.hex_05.hex_8f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_2_calc_eu
import Theorems.hex_18.hex_ec.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_3_calc_eu
import Theorems.hex_1a.hex_ec.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_4_calc_eu
import Theorems.hex_cd.hex_4f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_5_calc_eu
import Theorems.hex_65.hex_05.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_6_calc_eu
import Theorems.hex_b2.hex_5a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_7_calc_eu
import Theorems.hex_d7.hex_e1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_8_calc_eu
import Theorems.hex_60.hex_82.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_0_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRows02
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_2_0_19_calc (r : Fin 8) : taylorRowBox 0 2 0 19 r = tr0_2_0_19 r := by
  revert r
  decide +kernel
lemma tr0_2_0_20_calc (r : Fin 8) : taylorRowBox 0 2 0 20 r = tr0_2_0_20 r := by
  revert r
  decide +kernel
lemma tr0_2_0_mem_eu_oai (l : Fin 21) (r : Fin 8) : (tr0_2_0 l r).Mem (taylorRow 0 (nearNode 2) (nearDisplacement 2 0) l.val r) := by
  have he : taylorRowBox 0 2 0 l r = tr0_2_0 l r := by
    fin_cases l
    · exact tr0_2_0_0_calc_eu r
    · exact tr0_2_0_1_calc_eu r
    · exact tr0_2_0_2_calc_eu r
    · exact tr0_2_0_3_calc_eu r
    · exact tr0_2_0_4_calc_eu r
    · exact tr0_2_0_5_calc_eu r
    · exact tr0_2_0_6_calc_eu r
    · exact tr0_2_0_7_calc_eu r
    · exact tr0_2_0_8_calc_eu r
    · exact tr0_2_0_9_calc_eu r
    · exact tr0_2_0_10_calc_eu r
    · exact tr0_2_0_11_calc_eu r
    · exact tr0_2_0_12_calc_eu r
    · exact tr0_2_0_13_calc_eu r
    · exact tr0_2_0_14_calc_eu r
    · exact tr0_2_0_15_calc_eu r
    · exact tr0_2_0_16_calc_eu r
    · exact tr0_2_0_17_calc_eu r
    · exact tr0_2_0_18_calc_eu r
    · exact tr0_2_0_19_calc r
    · exact tr0_2_0_20_calc r
  rw [← he]
  exact taylorRowBox_mem_eu 0 2 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_2_0_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_2_0_mem_eu_oai
