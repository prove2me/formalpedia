-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_6_1_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:48:14.570241+00:00
-- url     : https://prove2.me/submissions/21464569-fd5e-456c-a28b-02f2afa1d98b

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023
import Theorems.hex_45.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_eu
import Theorems.hex_e5.hex_bc.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_0_calc_eu
import Theorems.hex_57.hex_09.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_10_calc_eu
import Theorems.hex_98.hex_eb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_11_calc_eu
import Theorems.hex_4c.hex_a2.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_12_calc_eu
import Theorems.hex_16.hex_ff.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_13_calc_eu
import Theorems.hex_79.hex_63.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_14_calc_eu
import Theorems.hex_b6.hex_7d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_15_calc_eu
import Theorems.hex_37.hex_ad.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_16_calc_eu
import Theorems.hex_d6.hex_fb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_19_calc_eu
import Theorems.hex_0e.hex_5e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_1_calc_eu
import Theorems.hex_d0.hex_24.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_20_calc_eu
import Theorems.hex_d6.hex_51.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_2_calc_eu
import Theorems.hex_e8.hex_24.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_3_calc_eu
import Theorems.hex_55.hex_fa.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_4_calc_eu
import Theorems.hex_7e.hex_de.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_5_calc_eu
import Theorems.hex_44.hex_6d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_6_calc_eu
import Theorems.hex_59.hex_32.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_7_calc_eu
import Theorems.hex_68.hex_af.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_8_calc_eu
import Theorems.hex_d4.hex_3a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_1_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRows06
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_6_1_17_calc (r : Fin 8) : taylorRowBox 0 6 1 17 r = tr0_6_1_17 r := by
  revert r
  decide +kernel
lemma tr0_6_1_18_calc (r : Fin 8) : taylorRowBox 0 6 1 18 r = tr0_6_1_18 r := by
  revert r
  decide +kernel
lemma tr0_6_1_mem_eu_oai (l : Fin 21) (r : Fin 8) : (tr0_6_1 l r).Mem (taylorRow 0 (nearNode 6) (nearDisplacement 6 1) l.val r) := by
  have he : taylorRowBox 0 6 1 l r = tr0_6_1 l r := by
    fin_cases l
    · exact tr0_6_1_0_calc_eu r
    · exact tr0_6_1_1_calc_eu r
    · exact tr0_6_1_2_calc_eu r
    · exact tr0_6_1_3_calc_eu r
    · exact tr0_6_1_4_calc_eu r
    · exact tr0_6_1_5_calc_eu r
    · exact tr0_6_1_6_calc_eu r
    · exact tr0_6_1_7_calc_eu r
    · exact tr0_6_1_8_calc_eu r
    · exact tr0_6_1_9_calc_eu r
    · exact tr0_6_1_10_calc_eu r
    · exact tr0_6_1_11_calc_eu r
    · exact tr0_6_1_12_calc_eu r
    · exact tr0_6_1_13_calc_eu r
    · exact tr0_6_1_14_calc_eu r
    · exact tr0_6_1_15_calc_eu r
    · exact tr0_6_1_16_calc_eu r
    · exact tr0_6_1_17_calc r
    · exact tr0_6_1_18_calc r
    · exact tr0_6_1_19_calc_eu r
    · exact tr0_6_1_20_calc_eu r
  rw [← he]
  exact taylorRowBox_mem_eu 0 6 1 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_6_1_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_6_1_mem_eu_oai
