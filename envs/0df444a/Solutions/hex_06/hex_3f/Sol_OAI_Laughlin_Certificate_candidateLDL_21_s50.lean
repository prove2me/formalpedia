-- Prove2me | solution 1 for OAI.Laughlin.Certificate.candidateLDL_21_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T23:37:50.854218+00:00
-- url     : https://prove2.me/submissions/7cc906bd-00d1-448f-8754-1a58415553c8

import Mathlib
import Definitions.hex_53.hex_36.Def_OAIQ050L000
import Definitions.hex_ba.hex_e5.Def_OAIQ050L002
import Definitions.hex_51.hex_5f.Def_OAIQ050L003
import Definitions.hex_3e.hex_2c.Def_OAIQ050L004
import Definitions.hex_cd.hex_83.Def_OAIQ050L005
import Theorems.hex_1b.hex_1f.Thm_OAI_Laughlin_Certificate_computeLDL_21_0_10_s50
import Theorems.hex_fb.hex_2d.Thm_OAI_Laughlin_Certificate_computeLDL_21_10_0_s50
import Theorems.hex_34.hex_4b.Thm_OAI_Laughlin_Certificate_computeLDL_21_10_10_s50
import Theorems.hex_8c.hex_57.Thm_OAI_Laughlin_Certificate_computeLDL_21_10_1_s50
import Theorems.hex_82.hex_c2.Thm_OAI_Laughlin_Certificate_computeLDL_21_10_2_s50
import Theorems.hex_05.hex_e3.Thm_OAI_Laughlin_Certificate_computeLDL_21_10_3_s50
import Theorems.hex_cc.hex_65.Thm_OAI_Laughlin_Certificate_computeLDL_21_10_4_s50
import Theorems.hex_8e.hex_73.Thm_OAI_Laughlin_Certificate_computeLDL_21_10_5_s50
import Theorems.hex_97.hex_28.Thm_OAI_Laughlin_Certificate_computeLDL_21_10_6_s50
import Theorems.hex_0c.hex_66.Thm_OAI_Laughlin_Certificate_computeLDL_21_10_7_s50
import Theorems.hex_a3.hex_75.Thm_OAI_Laughlin_Certificate_computeLDL_21_10_8_s50
import Theorems.hex_4e.hex_2b.Thm_OAI_Laughlin_Certificate_computeLDL_21_10_9_s50
import Theorems.hex_07.hex_e5.Thm_OAI_Laughlin_Certificate_computeLDL_21_1_10_s50
import Theorems.hex_1c.hex_5e.Thm_OAI_Laughlin_Certificate_computeLDL_21_2_10_s50
import Theorems.hex_96.hex_94.Thm_OAI_Laughlin_Certificate_computeLDL_21_2_1_s50
import Theorems.hex_75.hex_be.Thm_OAI_Laughlin_Certificate_computeLDL_21_2_2_s50
import Theorems.hex_ce.hex_92.Thm_OAI_Laughlin_Certificate_computeLDL_21_2_3_s50
import Theorems.hex_c7.hex_9c.Thm_OAI_Laughlin_Certificate_computeLDL_21_2_4_s50
import Theorems.hex_33.hex_26.Thm_OAI_Laughlin_Certificate_computeLDL_21_2_5_s50
import Theorems.hex_43.hex_fd.Thm_OAI_Laughlin_Certificate_computeLDL_21_2_6_s50
import Theorems.hex_74.hex_c9.Thm_OAI_Laughlin_Certificate_computeLDL_21_2_7_s50
import Theorems.hex_8a.hex_a8.Thm_OAI_Laughlin_Certificate_computeLDL_21_2_8_s50
import Theorems.hex_b7.hex_ad.Thm_OAI_Laughlin_Certificate_computeLDL_21_2_9_s50
import Theorems.hex_bd.hex_b6.Thm_OAI_Laughlin_Certificate_computeLDL_21_3_0_s50
import Theorems.hex_0c.hex_93.Thm_OAI_Laughlin_Certificate_computeLDL_21_3_10_s50
import Theorems.hex_c0.hex_c0.Thm_OAI_Laughlin_Certificate_computeLDL_21_3_1_s50
import Theorems.hex_86.hex_17.Thm_OAI_Laughlin_Certificate_computeLDL_21_3_2_s50
import Theorems.hex_9a.hex_ad.Thm_OAI_Laughlin_Certificate_computeLDL_21_3_3_s50
import Theorems.hex_41.hex_25.Thm_OAI_Laughlin_Certificate_computeLDL_21_3_4_s50
import Theorems.hex_3b.hex_d4.Thm_OAI_Laughlin_Certificate_computeLDL_21_3_5_s50
import Theorems.hex_0c.hex_d9.Thm_OAI_Laughlin_Certificate_computeLDL_21_3_6_s50
import Theorems.hex_53.hex_68.Thm_OAI_Laughlin_Certificate_computeLDL_21_3_7_s50
import Theorems.hex_89.hex_b3.Thm_OAI_Laughlin_Certificate_computeLDL_21_3_8_s50
import Theorems.hex_4e.hex_5d.Thm_OAI_Laughlin_Certificate_computeLDL_21_3_9_s50
import Theorems.hex_5f.hex_da.Thm_OAI_Laughlin_Certificate_computeLDL_21_4_0_s50
import Theorems.hex_9f.hex_d8.Thm_OAI_Laughlin_Certificate_computeLDL_21_4_10_s50
import Theorems.hex_ff.hex_d5.Thm_OAI_Laughlin_Certificate_computeLDL_21_4_1_s50
import Theorems.hex_38.hex_56.Thm_OAI_Laughlin_Certificate_computeLDL_21_4_2_s50
import Theorems.hex_51.hex_7c.Thm_OAI_Laughlin_Certificate_computeLDL_21_4_3_s50
import Theorems.hex_30.hex_a1.Thm_OAI_Laughlin_Certificate_computeLDL_21_4_4_s50
import Theorems.hex_e5.hex_4e.Thm_OAI_Laughlin_Certificate_computeLDL_21_4_5_s50
import Theorems.hex_0d.hex_98.Thm_OAI_Laughlin_Certificate_computeLDL_21_4_6_s50
import Theorems.hex_8b.hex_0c.Thm_OAI_Laughlin_Certificate_computeLDL_21_4_7_s50
import Theorems.hex_21.hex_a3.Thm_OAI_Laughlin_Certificate_computeLDL_21_4_8_s50
import Theorems.hex_11.hex_58.Thm_OAI_Laughlin_Certificate_computeLDL_21_4_9_s50
import Theorems.hex_55.hex_e6.Thm_OAI_Laughlin_Certificate_computeLDL_21_5_0_s50
import Theorems.hex_00.hex_09.Thm_OAI_Laughlin_Certificate_computeLDL_21_5_10_s50
import Theorems.hex_26.hex_83.Thm_OAI_Laughlin_Certificate_computeLDL_21_5_1_s50
import Theorems.hex_69.hex_9e.Thm_OAI_Laughlin_Certificate_computeLDL_21_5_2_s50
import Theorems.hex_60.hex_93.Thm_OAI_Laughlin_Certificate_computeLDL_21_5_3_s50
import Theorems.hex_b6.hex_43.Thm_OAI_Laughlin_Certificate_computeLDL_21_5_4_s50
import Theorems.hex_1d.hex_87.Thm_OAI_Laughlin_Certificate_computeLDL_21_5_5_s50
import Theorems.hex_24.hex_39.Thm_OAI_Laughlin_Certificate_computeLDL_21_5_6_s50
import Theorems.hex_04.hex_61.Thm_OAI_Laughlin_Certificate_computeLDL_21_5_7_s50
import Theorems.hex_61.hex_83.Thm_OAI_Laughlin_Certificate_computeLDL_21_5_8_s50
import Theorems.hex_11.hex_cc.Thm_OAI_Laughlin_Certificate_computeLDL_21_5_9_s50
import Theorems.hex_db.hex_47.Thm_OAI_Laughlin_Certificate_computeLDL_21_6_0_s50
import Theorems.hex_af.hex_46.Thm_OAI_Laughlin_Certificate_computeLDL_21_6_10_s50
import Theorems.hex_c6.hex_99.Thm_OAI_Laughlin_Certificate_computeLDL_21_6_1_s50
import Theorems.hex_13.hex_33.Thm_OAI_Laughlin_Certificate_computeLDL_21_6_2_s50
import Theorems.hex_df.hex_6f.Thm_OAI_Laughlin_Certificate_computeLDL_21_6_3_s50
import Theorems.hex_e7.hex_cf.Thm_OAI_Laughlin_Certificate_computeLDL_21_6_4_s50
import Theorems.hex_f3.hex_75.Thm_OAI_Laughlin_Certificate_computeLDL_21_6_5_s50
import Theorems.hex_e0.hex_3b.Thm_OAI_Laughlin_Certificate_computeLDL_21_6_6_s50
import Theorems.hex_2e.hex_4b.Thm_OAI_Laughlin_Certificate_computeLDL_21_6_7_s50
import Theorems.hex_71.hex_ef.Thm_OAI_Laughlin_Certificate_computeLDL_21_6_8_s50
import Theorems.hex_07.hex_30.Thm_OAI_Laughlin_Certificate_computeLDL_21_6_9_s50
import Theorems.hex_ff.hex_d3.Thm_OAI_Laughlin_Certificate_computeLDL_21_7_0_s50
import Theorems.hex_cc.hex_42.Thm_OAI_Laughlin_Certificate_computeLDL_21_7_10_s50
import Theorems.hex_d1.hex_78.Thm_OAI_Laughlin_Certificate_computeLDL_21_7_1_s50
import Theorems.hex_31.hex_b8.Thm_OAI_Laughlin_Certificate_computeLDL_21_7_2_s50
import Theorems.hex_5b.hex_c9.Thm_OAI_Laughlin_Certificate_computeLDL_21_7_3_s50
import Theorems.hex_54.hex_e6.Thm_OAI_Laughlin_Certificate_computeLDL_21_7_4_s50
import Theorems.hex_74.hex_6f.Thm_OAI_Laughlin_Certificate_computeLDL_21_7_5_s50
import Theorems.hex_07.hex_57.Thm_OAI_Laughlin_Certificate_computeLDL_21_7_6_s50
import Theorems.hex_19.hex_33.Thm_OAI_Laughlin_Certificate_computeLDL_21_7_7_s50
import Theorems.hex_96.hex_aa.Thm_OAI_Laughlin_Certificate_computeLDL_21_7_8_s50
import Theorems.hex_da.hex_0b.Thm_OAI_Laughlin_Certificate_computeLDL_21_7_9_s50
import Theorems.hex_57.hex_9c.Thm_OAI_Laughlin_Certificate_computeLDL_21_8_0_s50
import Theorems.hex_f8.hex_15.Thm_OAI_Laughlin_Certificate_computeLDL_21_8_10_s50
import Theorems.hex_e2.hex_83.Thm_OAI_Laughlin_Certificate_computeLDL_21_8_1_s50
import Theorems.hex_96.hex_0a.Thm_OAI_Laughlin_Certificate_computeLDL_21_8_2_s50
import Theorems.hex_c9.hex_d4.Thm_OAI_Laughlin_Certificate_computeLDL_21_8_3_s50
import Theorems.hex_88.hex_b9.Thm_OAI_Laughlin_Certificate_computeLDL_21_8_4_s50
import Theorems.hex_03.hex_49.Thm_OAI_Laughlin_Certificate_computeLDL_21_8_5_s50
import Theorems.hex_1d.hex_81.Thm_OAI_Laughlin_Certificate_computeLDL_21_8_6_s50
import Theorems.hex_70.hex_25.Thm_OAI_Laughlin_Certificate_computeLDL_21_8_7_s50
import Theorems.hex_0e.hex_3e.Thm_OAI_Laughlin_Certificate_computeLDL_21_8_8_s50
import Theorems.hex_82.hex_bb.Thm_OAI_Laughlin_Certificate_computeLDL_21_8_9_s50
import Theorems.hex_01.hex_2c.Thm_OAI_Laughlin_Certificate_computeLDL_21_9_0_s50
import Theorems.hex_c7.hex_7a.Thm_OAI_Laughlin_Certificate_computeLDL_21_9_10_s50
import Theorems.hex_9e.hex_07.Thm_OAI_Laughlin_Certificate_computeLDL_21_9_1_s50
import Theorems.hex_97.hex_00.Thm_OAI_Laughlin_Certificate_computeLDL_21_9_2_s50
import Theorems.hex_e1.hex_74.Thm_OAI_Laughlin_Certificate_computeLDL_21_9_3_s50
import Theorems.hex_13.hex_a5.Thm_OAI_Laughlin_Certificate_computeLDL_21_9_4_s50
import Theorems.hex_25.hex_97.Thm_OAI_Laughlin_Certificate_computeLDL_21_9_5_s50
import Theorems.hex_6d.hex_24.Thm_OAI_Laughlin_Certificate_computeLDL_21_9_6_s50
import Theorems.hex_a0.hex_60.Thm_OAI_Laughlin_Certificate_computeLDL_21_9_7_s50
import Theorems.hex_fa.hex_7b.Thm_OAI_Laughlin_Certificate_computeLDL_21_9_8_s50
import Theorems.hex_70.hex_01.Thm_OAI_Laughlin_Certificate_computeLDL_21_9_9_s50

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FourBody_MatrixCompute
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate.MatrixCompute

open scoped BigOperators

theorem middle_apply (D : ℕ) (Y : Matrix (Fin ((D+1)/2)) (Fin ((D+1)/2)) ℚ)
    (i j : Fin ((D+1)/2)) :
    middle D Y i j =
      (if i = j then ((if copyLabel i = 1 then 2 else 0) + (3/10^6 : ℚ)) * copyWeight D i else 0) -
        copyWeight D i * Y i j * copyWeight D j := by
  simp only [middle, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_apply]

theorem compressed_apply (D : ℕ) (Y Z : Matrix (Fin ((D+1)/2)) (Fin ((D+1)/2)) ℚ)
    (i j : Fin ((D+1)/2)) :
    compressed D Y Z i j =
      ∑ k, (∑ l, Z i l *
        ((if l = k then ((if copyLabel l = 1 then 2 else 0) + (3/10^6 : ℚ)) * copyWeight D l else 0) -
          copyWeight D l * Y l k * copyWeight D k)) * Z k j := by
  simp only [compressed, Matrix.mul_apply, middle_apply]

theorem ldl_apply {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ)
    (i j : Fin n) :
    (L * Matrix.diagonal d * L.transpose) i j = ∑ k, L i k * d k * L j k := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

end Laughlin.Certificate.MatrixCompute

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL00Batch21
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_21_0_0 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 0 0 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 0 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_0_1 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 0 1 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 0 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_0_2 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 0 2 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 0 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_0_3 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 0 3 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 0 3 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_0_4 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 0 4 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 0 4 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_0_5 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 0 5 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 0 5 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_0_6 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 0 6 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 0 6 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_0_7 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 0 7 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 0 7 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_0_8 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 0 8 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 0 8 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_0_9 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 0 9 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 0 9 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL01Batch21
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_21_1_0 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 1 0 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 1 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_1_1 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 1 1 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 1 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_1_2 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 1 2 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 1 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_1_3 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 1 3 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 1 3 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_1_4 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 1 4 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 1 4 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_1_5 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 1 5 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 1 5 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_1_6 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 1 6 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 1 6 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_1_7 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 1 7 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 1 7 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_1_8 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 1 8 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 1 8 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_21_1_9 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 1 9 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 1 9 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL02Batch21
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_21_2_0 : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 2 0 =
    (lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose) 2 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_LDLData21
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem candidateLDL_21_s50_oai : MatrixCompute.compressed 21 candidateY_21 candidateZ_21 =
    lower_21 * Matrix.diagonal pivots_21 * lower_21.transpose := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact computeLDL_21_0_0
  · exact computeLDL_21_0_1
  · exact computeLDL_21_0_2
  · exact computeLDL_21_0_3
  · exact computeLDL_21_0_4
  · exact computeLDL_21_0_5
  · exact computeLDL_21_0_6
  · exact computeLDL_21_0_7
  · exact computeLDL_21_0_8
  · exact computeLDL_21_0_9
  · exact computeLDL_21_0_10_s50
  · exact computeLDL_21_1_0
  · exact computeLDL_21_1_1
  · exact computeLDL_21_1_2
  · exact computeLDL_21_1_3
  · exact computeLDL_21_1_4
  · exact computeLDL_21_1_5
  · exact computeLDL_21_1_6
  · exact computeLDL_21_1_7
  · exact computeLDL_21_1_8
  · exact computeLDL_21_1_9
  · exact computeLDL_21_1_10_s50
  · exact computeLDL_21_2_0
  · exact computeLDL_21_2_1_s50
  · exact computeLDL_21_2_2_s50
  · exact computeLDL_21_2_3_s50
  · exact computeLDL_21_2_4_s50
  · exact computeLDL_21_2_5_s50
  · exact computeLDL_21_2_6_s50
  · exact computeLDL_21_2_7_s50
  · exact computeLDL_21_2_8_s50
  · exact computeLDL_21_2_9_s50
  · exact computeLDL_21_2_10_s50
  · exact computeLDL_21_3_0_s50
  · exact computeLDL_21_3_1_s50
  · exact computeLDL_21_3_2_s50
  · exact computeLDL_21_3_3_s50
  · exact computeLDL_21_3_4_s50
  · exact computeLDL_21_3_5_s50
  · exact computeLDL_21_3_6_s50
  · exact computeLDL_21_3_7_s50
  · exact computeLDL_21_3_8_s50
  · exact computeLDL_21_3_9_s50
  · exact computeLDL_21_3_10_s50
  · exact computeLDL_21_4_0_s50
  · exact computeLDL_21_4_1_s50
  · exact computeLDL_21_4_2_s50
  · exact computeLDL_21_4_3_s50
  · exact computeLDL_21_4_4_s50
  · exact computeLDL_21_4_5_s50
  · exact computeLDL_21_4_6_s50
  · exact computeLDL_21_4_7_s50
  · exact computeLDL_21_4_8_s50
  · exact computeLDL_21_4_9_s50
  · exact computeLDL_21_4_10_s50
  · exact computeLDL_21_5_0_s50
  · exact computeLDL_21_5_1_s50
  · exact computeLDL_21_5_2_s50
  · exact computeLDL_21_5_3_s50
  · exact computeLDL_21_5_4_s50
  · exact computeLDL_21_5_5_s50
  · exact computeLDL_21_5_6_s50
  · exact computeLDL_21_5_7_s50
  · exact computeLDL_21_5_8_s50
  · exact computeLDL_21_5_9_s50
  · exact computeLDL_21_5_10_s50
  · exact computeLDL_21_6_0_s50
  · exact computeLDL_21_6_1_s50
  · exact computeLDL_21_6_2_s50
  · exact computeLDL_21_6_3_s50
  · exact computeLDL_21_6_4_s50
  · exact computeLDL_21_6_5_s50
  · exact computeLDL_21_6_6_s50
  · exact computeLDL_21_6_7_s50
  · exact computeLDL_21_6_8_s50
  · exact computeLDL_21_6_9_s50
  · exact computeLDL_21_6_10_s50
  · exact computeLDL_21_7_0_s50
  · exact computeLDL_21_7_1_s50
  · exact computeLDL_21_7_2_s50
  · exact computeLDL_21_7_3_s50
  · exact computeLDL_21_7_4_s50
  · exact computeLDL_21_7_5_s50
  · exact computeLDL_21_7_6_s50
  · exact computeLDL_21_7_7_s50
  · exact computeLDL_21_7_8_s50
  · exact computeLDL_21_7_9_s50
  · exact computeLDL_21_7_10_s50
  · exact computeLDL_21_8_0_s50
  · exact computeLDL_21_8_1_s50
  · exact computeLDL_21_8_2_s50
  · exact computeLDL_21_8_3_s50
  · exact computeLDL_21_8_4_s50
  · exact computeLDL_21_8_5_s50
  · exact computeLDL_21_8_6_s50
  · exact computeLDL_21_8_7_s50
  · exact computeLDL_21_8_8_s50
  · exact computeLDL_21_8_9_s50
  · exact computeLDL_21_8_10_s50
  · exact computeLDL_21_9_0_s50
  · exact computeLDL_21_9_1_s50
  · exact computeLDL_21_9_2_s50
  · exact computeLDL_21_9_3_s50
  · exact computeLDL_21_9_4_s50
  · exact computeLDL_21_9_5_s50
  · exact computeLDL_21_9_6_s50
  · exact computeLDL_21_9_7_s50
  · exact computeLDL_21_9_8_s50
  · exact computeLDL_21_9_9_s50
  · exact computeLDL_21_9_10_s50
  · exact computeLDL_21_10_0_s50
  · exact computeLDL_21_10_1_s50
  · exact computeLDL_21_10_2_s50
  · exact computeLDL_21_10_3_s50
  · exact computeLDL_21_10_4_s50
  · exact computeLDL_21_10_5_s50
  · exact computeLDL_21_10_6_s50
  · exact computeLDL_21_10_7_s50
  · exact computeLDL_21_10_8_s50
  · exact computeLDL_21_10_9_s50
  · exact computeLDL_21_10_10_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.candidateLDL_21_s50_oai := @OAI.Laughlin.Certificate.candidateLDL_21_s50_oai
