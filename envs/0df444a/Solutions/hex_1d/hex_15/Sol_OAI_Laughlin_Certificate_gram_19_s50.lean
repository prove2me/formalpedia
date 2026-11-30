-- Prove2me | solution 1 for OAI.Laughlin.Certificate.gram_19_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-01T13:12:59.54763+00:00
-- url     : https://prove2.me/submissions/d9335296-c020-4528-8af1-6323ef32cee0

import Mathlib
import Definitions.hex_51.hex_5f.Def_OAIQ050L003
import Definitions.hex_01.hex_e5.Def_OAIQ050L010
import Theorems.hex_1c.hex_e6.Thm_OAI_Laughlin_Certificate_source_gram_19_11_11_s50
import Theorems.hex_dd.hex_d2.Thm_OAI_Laughlin_Certificate_source_gram_19_11_13_s50
import Theorems.hex_01.hex_1a.Thm_OAI_Laughlin_Certificate_source_gram_19_11_15_s50
import Theorems.hex_b1.hex_fb.Thm_OAI_Laughlin_Certificate_source_gram_19_11_17_s50
import Theorems.hex_77.hex_1a.Thm_OAI_Laughlin_Certificate_source_gram_19_11_19_s50
import Theorems.hex_77.hex_cd.Thm_OAI_Laughlin_Certificate_source_gram_19_11_1_s50
import Theorems.hex_6b.hex_37.Thm_OAI_Laughlin_Certificate_source_gram_19_11_3_s50
import Theorems.hex_a2.hex_1d.Thm_OAI_Laughlin_Certificate_source_gram_19_11_5_s50
import Theorems.hex_69.hex_e9.Thm_OAI_Laughlin_Certificate_source_gram_19_11_7_s50
import Theorems.hex_fa.hex_05.Thm_OAI_Laughlin_Certificate_source_gram_19_11_9_s50
import Theorems.hex_08.hex_cf.Thm_OAI_Laughlin_Certificate_source_gram_19_13_11_s50
import Theorems.hex_d2.hex_ff.Thm_OAI_Laughlin_Certificate_source_gram_19_13_13_s50
import Theorems.hex_fb.hex_df.Thm_OAI_Laughlin_Certificate_source_gram_19_13_15_s50
import Theorems.hex_ed.hex_30.Thm_OAI_Laughlin_Certificate_source_gram_19_13_17_s50
import Theorems.hex_42.hex_8b.Thm_OAI_Laughlin_Certificate_source_gram_19_13_19_s50
import Theorems.hex_32.hex_9c.Thm_OAI_Laughlin_Certificate_source_gram_19_13_1_s50
import Theorems.hex_07.hex_36.Thm_OAI_Laughlin_Certificate_source_gram_19_13_3_s50
import Theorems.hex_0a.hex_40.Thm_OAI_Laughlin_Certificate_source_gram_19_13_5_s50
import Theorems.hex_c5.hex_98.Thm_OAI_Laughlin_Certificate_source_gram_19_13_7_s50
import Theorems.hex_41.hex_3c.Thm_OAI_Laughlin_Certificate_source_gram_19_13_9_s50
import Theorems.hex_9c.hex_5d.Thm_OAI_Laughlin_Certificate_source_gram_19_15_11_s50
import Theorems.hex_fc.hex_a2.Thm_OAI_Laughlin_Certificate_source_gram_19_15_13_s50
import Theorems.hex_93.hex_fa.Thm_OAI_Laughlin_Certificate_source_gram_19_15_15_s50
import Theorems.hex_2f.hex_a2.Thm_OAI_Laughlin_Certificate_source_gram_19_15_17_s50
import Theorems.hex_27.hex_2a.Thm_OAI_Laughlin_Certificate_source_gram_19_15_19_s50
import Theorems.hex_df.hex_80.Thm_OAI_Laughlin_Certificate_source_gram_19_15_1_s50
import Theorems.hex_e8.hex_31.Thm_OAI_Laughlin_Certificate_source_gram_19_15_3_s50
import Theorems.hex_ed.hex_68.Thm_OAI_Laughlin_Certificate_source_gram_19_15_5_s50
import Theorems.hex_85.hex_b2.Thm_OAI_Laughlin_Certificate_source_gram_19_15_7_s50
import Theorems.hex_a1.hex_4c.Thm_OAI_Laughlin_Certificate_source_gram_19_15_9_s50
import Theorems.hex_66.hex_cb.Thm_OAI_Laughlin_Certificate_source_gram_19_17_11_s50
import Theorems.hex_e0.hex_2e.Thm_OAI_Laughlin_Certificate_source_gram_19_17_13_s50
import Theorems.hex_73.hex_8b.Thm_OAI_Laughlin_Certificate_source_gram_19_17_15_s50
import Theorems.hex_85.hex_95.Thm_OAI_Laughlin_Certificate_source_gram_19_17_17_s50
import Theorems.hex_b9.hex_af.Thm_OAI_Laughlin_Certificate_source_gram_19_17_19_s50
import Theorems.hex_eb.hex_82.Thm_OAI_Laughlin_Certificate_source_gram_19_17_1_s50
import Theorems.hex_6d.hex_0f.Thm_OAI_Laughlin_Certificate_source_gram_19_17_3_s50
import Theorems.hex_4b.hex_37.Thm_OAI_Laughlin_Certificate_source_gram_19_17_5_s50
import Theorems.hex_bd.hex_f4.Thm_OAI_Laughlin_Certificate_source_gram_19_17_7_s50
import Theorems.hex_97.hex_0c.Thm_OAI_Laughlin_Certificate_source_gram_19_17_9_s50
import Theorems.hex_ca.hex_b0.Thm_OAI_Laughlin_Certificate_source_gram_19_19_11_s50
import Theorems.hex_84.hex_b0.Thm_OAI_Laughlin_Certificate_source_gram_19_19_13_s50
import Theorems.hex_4a.hex_52.Thm_OAI_Laughlin_Certificate_source_gram_19_19_15_s50
import Theorems.hex_34.hex_b9.Thm_OAI_Laughlin_Certificate_source_gram_19_19_17_s50
import Theorems.hex_6d.hex_70.Thm_OAI_Laughlin_Certificate_source_gram_19_19_19_s50
import Theorems.hex_6c.hex_50.Thm_OAI_Laughlin_Certificate_source_gram_19_19_1_s50
import Theorems.hex_41.hex_a3.Thm_OAI_Laughlin_Certificate_source_gram_19_19_3_s50
import Theorems.hex_af.hex_80.Thm_OAI_Laughlin_Certificate_source_gram_19_19_5_s50
import Theorems.hex_b5.hex_37.Thm_OAI_Laughlin_Certificate_source_gram_19_19_7_s50
import Theorems.hex_23.hex_e0.Thm_OAI_Laughlin_Certificate_source_gram_19_19_9_s50
import Theorems.hex_b7.hex_ea.Thm_OAI_Laughlin_Certificate_source_gram_19_3_15_s50
import Theorems.hex_b3.hex_df.Thm_OAI_Laughlin_Certificate_source_gram_19_3_19_s50
import Theorems.hex_e0.hex_65.Thm_OAI_Laughlin_Certificate_source_gram_19_3_1_s50
import Theorems.hex_ea.hex_8c.Thm_OAI_Laughlin_Certificate_source_gram_19_5_11_s50
import Theorems.hex_6b.hex_ea.Thm_OAI_Laughlin_Certificate_source_gram_19_5_13_s50
import Theorems.hex_8e.hex_78.Thm_OAI_Laughlin_Certificate_source_gram_19_5_15_s50
import Theorems.hex_a6.hex_51.Thm_OAI_Laughlin_Certificate_source_gram_19_5_17_s50
import Theorems.hex_f3.hex_44.Thm_OAI_Laughlin_Certificate_source_gram_19_5_19_s50
import Theorems.hex_c5.hex_11.Thm_OAI_Laughlin_Certificate_source_gram_19_5_1_s50
import Theorems.hex_8a.hex_e2.Thm_OAI_Laughlin_Certificate_source_gram_19_5_3_s50
import Theorems.hex_f1.hex_1e.Thm_OAI_Laughlin_Certificate_source_gram_19_5_5_s50
import Theorems.hex_0c.hex_53.Thm_OAI_Laughlin_Certificate_source_gram_19_5_9_s50
import Theorems.hex_af.hex_5c.Thm_OAI_Laughlin_Certificate_source_gram_19_7_11_s50
import Theorems.hex_95.hex_17.Thm_OAI_Laughlin_Certificate_source_gram_19_7_13_s50
import Theorems.hex_97.hex_58.Thm_OAI_Laughlin_Certificate_source_gram_19_7_15_s50
import Theorems.hex_8a.hex_23.Thm_OAI_Laughlin_Certificate_source_gram_19_7_17_s50
import Theorems.hex_88.hex_e1.Thm_OAI_Laughlin_Certificate_source_gram_19_7_19_s50
import Theorems.hex_22.hex_98.Thm_OAI_Laughlin_Certificate_source_gram_19_7_1_s50
import Theorems.hex_6e.hex_5c.Thm_OAI_Laughlin_Certificate_source_gram_19_7_3_s50
import Theorems.hex_18.hex_a3.Thm_OAI_Laughlin_Certificate_source_gram_19_7_5_s50
import Theorems.hex_30.hex_08.Thm_OAI_Laughlin_Certificate_source_gram_19_7_7_s50
import Theorems.hex_1d.hex_29.Thm_OAI_Laughlin_Certificate_source_gram_19_7_9_s50
import Theorems.hex_b2.hex_1c.Thm_OAI_Laughlin_Certificate_source_gram_19_9_11_s50
import Theorems.hex_03.hex_da.Thm_OAI_Laughlin_Certificate_source_gram_19_9_13_s50
import Theorems.hex_2c.hex_56.Thm_OAI_Laughlin_Certificate_source_gram_19_9_15_s50
import Theorems.hex_5b.hex_c9.Thm_OAI_Laughlin_Certificate_source_gram_19_9_17_s50
import Theorems.hex_f2.hex_07.Thm_OAI_Laughlin_Certificate_source_gram_19_9_19_s50
import Theorems.hex_fe.hex_35.Thm_OAI_Laughlin_Certificate_source_gram_19_9_1_s50
import Theorems.hex_0a.hex_1b.Thm_OAI_Laughlin_Certificate_source_gram_19_9_3_s50
import Theorems.hex_2e.hex_cf.Thm_OAI_Laughlin_Certificate_source_gram_19_9_5_s50
import Theorems.hex_fd.hex_b7.Thm_OAI_Laughlin_Certificate_source_gram_19_9_7_s50
import Theorems.hex_ad.hex_a6.Thm_OAI_Laughlin_Certificate_source_gram_19_9_9_s50

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeQuadruples19
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeQuadruples_19 : GramCompute.quadruples 19 = [(0,1,2,17), (0,1,3,16), (0,1,4,15), (0,1,5,14), (0,1,6,13), (0,1,7,12), (0,1,8,11), (0,1,9,10), (0,2,3,15), (0,2,4,14), (0,2,5,13), (0,2,6,12), (0,2,7,11), (0,2,8,10), (0,3,4,13), (0,3,5,12), (0,3,6,11), (0,3,7,10), (0,3,8,9), (0,4,5,11), (0,4,6,10), (0,4,7,9), (0,5,6,9), (0,5,7,8), (1,2,3,14), (1,2,4,13), (1,2,5,12), (1,2,6,11), (1,2,7,10), (1,2,8,9), (1,3,4,12), (1,3,5,11), (1,3,6,10), (1,3,7,9), (1,4,5,10), (1,4,6,9), (1,4,7,8), (1,5,6,8), (2,3,4,11), (2,3,5,10), (2,3,6,9), (2,3,7,8), (2,4,5,9), (2,4,6,8), (2,5,6,7), (3,4,5,8), (3,4,6,7)] := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeGram01Batch19
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeGram_19_1_1 : GramCompute.ZFast 19 1 1 = (12804747411456000 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

theorem computeGram_19_1_3 : GramCompute.ZFast 19 1 3 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

theorem computeGram_19_1_5 : GramCompute.ZFast 19 1 5 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

theorem computeGram_19_1_7 : GramCompute.ZFast 19 1 7 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

theorem computeGram_19_1_9 : GramCompute.ZFast 19 1 9 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

theorem computeGram_19_1_11 : GramCompute.ZFast 19 1 11 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

theorem computeGram_19_1_13 : GramCompute.ZFast 19 1 13 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

theorem computeGram_19_1_15 : GramCompute.ZFast 19 1 15 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

theorem computeGram_19_1_17 : GramCompute.ZFast 19 1 17 = (-50018544576000 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

theorem computeGram_19_1_19 : GramCompute.ZFast 19 1 19 = (3801409387776000 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeGram03Batch19
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeGram_19_3_3 : GramCompute.ZFast 19 3 3 = (125536739328000 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

theorem computeGram_19_3_5 : GramCompute.ZFast 19 3 5 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

theorem computeGram_19_3_7 : GramCompute.ZFast 19 3 7 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

theorem computeGram_19_3_9 : GramCompute.ZFast 19 3 9 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

theorem computeGram_19_3_11 : GramCompute.ZFast 19 3 11 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

theorem computeGram_19_3_13 : GramCompute.ZFast 19 3 13 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

theorem computeGram_19_3_17 : GramCompute.ZFast 19 3 17 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeGram05Batch19
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeGram_19_5_7 : GramCompute.ZFast 19 5 7 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_19]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FourBody_FastChoose
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem U_eq_fast (c z T p : ℕ) : U c z T p = UFast c z T p := by
  simp only [U, UFast, Nat.choose_eq_fast_choose]

theorem V_eq_fast (r D T p j k : ℕ) : V r D T p j k = VFast r D T p j k := by
  simp only [V, VFast, U_eq_fast]

theorem L_eq_fast (D r : ℕ) (A : ℕ × ℕ × ℕ × ℕ) : L D r A = LFast D r A := by
  simp only [L, LFast, V_eq_fast]

theorem Z_eq_fast (D r s : ℕ) : Z D r s = ZFast D r s := by
  simp only [Z, ZFast, L_eq_fast]

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FourBody_NumericBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem Z_eq_gramCompute (D r s : ℕ) : Z D r s = GramCompute.ZFast D r s := by
  exact Z_eq_fast D r s

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_GramData19
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem source_gram_19_1_1 : Z 19 1 1 = (12804747411456000 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_1_1

theorem source_gram_19_1_3 : Z 19 1 3 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_1_3

theorem source_gram_19_1_5 : Z 19 1 5 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_1_5

theorem source_gram_19_1_7 : Z 19 1 7 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_1_7

theorem source_gram_19_1_9 : Z 19 1 9 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_1_9

theorem source_gram_19_1_11 : Z 19 1 11 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_1_11

theorem source_gram_19_1_13 : Z 19 1 13 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_1_13

theorem source_gram_19_1_15 : Z 19 1 15 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_1_15

theorem source_gram_19_1_17 : Z 19 1 17 = (-50018544576000 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_1_17

theorem source_gram_19_1_19 : Z 19 1 19 = (3801409387776000 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_1_19

theorem source_gram_19_3_3 : Z 19 3 3 = (125536739328000 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_3_3

theorem source_gram_19_3_5 : Z 19 3 5 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_3_5

theorem source_gram_19_3_7 : Z 19 3 7 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_3_7

theorem source_gram_19_3_9 : Z 19 3 9 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_3_9

theorem source_gram_19_3_11 : Z 19 3 11 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_3_11

theorem source_gram_19_3_13 : Z 19 3 13 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_3_13

theorem source_gram_19_3_17 : Z 19 3 17 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_3_17

theorem source_gram_19_5_7 : Z 19 5 7 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_19_5_7

theorem gram_19_s50_oai : gramRational 19 = candidateZ_19 := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact source_gram_19_1_1
  · exact source_gram_19_1_3
  · exact source_gram_19_1_5
  · exact source_gram_19_1_7
  · exact source_gram_19_1_9
  · exact source_gram_19_1_11
  · exact source_gram_19_1_13
  · exact source_gram_19_1_15
  · exact source_gram_19_1_17
  · exact source_gram_19_1_19
  · exact source_gram_19_3_1_s50
  · exact source_gram_19_3_3
  · exact source_gram_19_3_5
  · exact source_gram_19_3_7
  · exact source_gram_19_3_9
  · exact source_gram_19_3_11
  · exact source_gram_19_3_13
  · exact source_gram_19_3_15_s50
  · exact source_gram_19_3_17
  · exact source_gram_19_3_19_s50
  · exact source_gram_19_5_1_s50
  · exact source_gram_19_5_3_s50
  · exact source_gram_19_5_5_s50
  · exact source_gram_19_5_7
  · exact source_gram_19_5_9_s50
  · exact source_gram_19_5_11_s50
  · exact source_gram_19_5_13_s50
  · exact source_gram_19_5_15_s50
  · exact source_gram_19_5_17_s50
  · exact source_gram_19_5_19_s50
  · exact source_gram_19_7_1_s50
  · exact source_gram_19_7_3_s50
  · exact source_gram_19_7_5_s50
  · exact source_gram_19_7_7_s50
  · exact source_gram_19_7_9_s50
  · exact source_gram_19_7_11_s50
  · exact source_gram_19_7_13_s50
  · exact source_gram_19_7_15_s50
  · exact source_gram_19_7_17_s50
  · exact source_gram_19_7_19_s50
  · exact source_gram_19_9_1_s50
  · exact source_gram_19_9_3_s50
  · exact source_gram_19_9_5_s50
  · exact source_gram_19_9_7_s50
  · exact source_gram_19_9_9_s50
  · exact source_gram_19_9_11_s50
  · exact source_gram_19_9_13_s50
  · exact source_gram_19_9_15_s50
  · exact source_gram_19_9_17_s50
  · exact source_gram_19_9_19_s50
  · exact source_gram_19_11_1_s50
  · exact source_gram_19_11_3_s50
  · exact source_gram_19_11_5_s50
  · exact source_gram_19_11_7_s50
  · exact source_gram_19_11_9_s50
  · exact source_gram_19_11_11_s50
  · exact source_gram_19_11_13_s50
  · exact source_gram_19_11_15_s50
  · exact source_gram_19_11_17_s50
  · exact source_gram_19_11_19_s50
  · exact source_gram_19_13_1_s50
  · exact source_gram_19_13_3_s50
  · exact source_gram_19_13_5_s50
  · exact source_gram_19_13_7_s50
  · exact source_gram_19_13_9_s50
  · exact source_gram_19_13_11_s50
  · exact source_gram_19_13_13_s50
  · exact source_gram_19_13_15_s50
  · exact source_gram_19_13_17_s50
  · exact source_gram_19_13_19_s50
  · exact source_gram_19_15_1_s50
  · exact source_gram_19_15_3_s50
  · exact source_gram_19_15_5_s50
  · exact source_gram_19_15_7_s50
  · exact source_gram_19_15_9_s50
  · exact source_gram_19_15_11_s50
  · exact source_gram_19_15_13_s50
  · exact source_gram_19_15_15_s50
  · exact source_gram_19_15_17_s50
  · exact source_gram_19_15_19_s50
  · exact source_gram_19_17_1_s50
  · exact source_gram_19_17_3_s50
  · exact source_gram_19_17_5_s50
  · exact source_gram_19_17_7_s50
  · exact source_gram_19_17_9_s50
  · exact source_gram_19_17_11_s50
  · exact source_gram_19_17_13_s50
  · exact source_gram_19_17_15_s50
  · exact source_gram_19_17_17_s50
  · exact source_gram_19_17_19_s50
  · exact source_gram_19_19_1_s50
  · exact source_gram_19_19_3_s50
  · exact source_gram_19_19_5_s50
  · exact source_gram_19_19_7_s50
  · exact source_gram_19_19_9_s50
  · exact source_gram_19_19_11_s50
  · exact source_gram_19_19_13_s50
  · exact source_gram_19_19_15_s50
  · exact source_gram_19_19_17_s50
  · exact source_gram_19_19_19_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.gram_19_s50_oai := @OAI.Laughlin.Certificate.gram_19_s50_oai
