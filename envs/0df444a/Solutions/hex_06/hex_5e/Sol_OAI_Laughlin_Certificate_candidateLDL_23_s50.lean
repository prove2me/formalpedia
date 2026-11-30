-- Prove2me | solution 1 for OAI.Laughlin.Certificate.candidateLDL_23_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T23:39:34.991978+00:00
-- url     : https://prove2.me/submissions/bb98a151-af56-4018-9f98-14bddb5c9f19

import Mathlib
import Definitions.hex_53.hex_36.Def_OAIQ050L000
import Definitions.hex_51.hex_5f.Def_OAIQ050L003
import Definitions.hex_cd.hex_83.Def_OAIQ050L005
import Theorems.hex_82.hex_93.Thm_OAI_Laughlin_Certificate_computeLDL_23_0_10_s50
import Theorems.hex_43.hex_48.Thm_OAI_Laughlin_Certificate_computeLDL_23_0_11_s50
import Theorems.hex_0d.hex_ba.Thm_OAI_Laughlin_Certificate_computeLDL_23_10_0_s50
import Theorems.hex_2a.hex_a3.Thm_OAI_Laughlin_Certificate_computeLDL_23_10_10_s50
import Theorems.hex_90.hex_c6.Thm_OAI_Laughlin_Certificate_computeLDL_23_10_11_s50
import Theorems.hex_72.hex_4f.Thm_OAI_Laughlin_Certificate_computeLDL_23_10_1_s50
import Theorems.hex_95.hex_88.Thm_OAI_Laughlin_Certificate_computeLDL_23_10_2_s50
import Theorems.hex_39.hex_b1.Thm_OAI_Laughlin_Certificate_computeLDL_23_10_3_s50
import Theorems.hex_5f.hex_24.Thm_OAI_Laughlin_Certificate_computeLDL_23_10_4_s50
import Theorems.hex_8a.hex_c8.Thm_OAI_Laughlin_Certificate_computeLDL_23_10_5_s50
import Theorems.hex_56.hex_63.Thm_OAI_Laughlin_Certificate_computeLDL_23_10_6_s50
import Theorems.hex_20.hex_4e.Thm_OAI_Laughlin_Certificate_computeLDL_23_10_7_s50
import Theorems.hex_50.hex_05.Thm_OAI_Laughlin_Certificate_computeLDL_23_10_8_s50
import Theorems.hex_e3.hex_34.Thm_OAI_Laughlin_Certificate_computeLDL_23_10_9_s50
import Theorems.hex_c4.hex_bd.Thm_OAI_Laughlin_Certificate_computeLDL_23_11_0_s50
import Theorems.hex_46.hex_bc.Thm_OAI_Laughlin_Certificate_computeLDL_23_11_10_s50
import Theorems.hex_ba.hex_dc.Thm_OAI_Laughlin_Certificate_computeLDL_23_11_11_s50
import Theorems.hex_47.hex_cc.Thm_OAI_Laughlin_Certificate_computeLDL_23_11_1_s50
import Theorems.hex_11.hex_b1.Thm_OAI_Laughlin_Certificate_computeLDL_23_11_2_s50
import Theorems.hex_32.hex_79.Thm_OAI_Laughlin_Certificate_computeLDL_23_11_3_s50
import Theorems.hex_a6.hex_7e.Thm_OAI_Laughlin_Certificate_computeLDL_23_11_4_s50
import Theorems.hex_21.hex_4a.Thm_OAI_Laughlin_Certificate_computeLDL_23_11_5_s50
import Theorems.hex_31.hex_89.Thm_OAI_Laughlin_Certificate_computeLDL_23_11_6_s50
import Theorems.hex_35.hex_0d.Thm_OAI_Laughlin_Certificate_computeLDL_23_11_7_s50
import Theorems.hex_f5.hex_00.Thm_OAI_Laughlin_Certificate_computeLDL_23_11_8_s50
import Theorems.hex_e7.hex_cf.Thm_OAI_Laughlin_Certificate_computeLDL_23_11_9_s50
import Theorems.hex_e8.hex_35.Thm_OAI_Laughlin_Certificate_computeLDL_23_1_10_s50
import Theorems.hex_8a.hex_52.Thm_OAI_Laughlin_Certificate_computeLDL_23_1_11_s50
import Theorems.hex_ed.hex_4e.Thm_OAI_Laughlin_Certificate_computeLDL_23_2_10_s50
import Theorems.hex_9e.hex_67.Thm_OAI_Laughlin_Certificate_computeLDL_23_2_11_s50
import Theorems.hex_fd.hex_18.Thm_OAI_Laughlin_Certificate_computeLDL_23_2_3_s50
import Theorems.hex_e8.hex_76.Thm_OAI_Laughlin_Certificate_computeLDL_23_2_4_s50
import Theorems.hex_61.hex_fe.Thm_OAI_Laughlin_Certificate_computeLDL_23_2_5_s50
import Theorems.hex_01.hex_e1.Thm_OAI_Laughlin_Certificate_computeLDL_23_2_6_s50
import Theorems.hex_9a.hex_07.Thm_OAI_Laughlin_Certificate_computeLDL_23_2_7_s50
import Theorems.hex_56.hex_5b.Thm_OAI_Laughlin_Certificate_computeLDL_23_2_8_s50
import Theorems.hex_ef.hex_9e.Thm_OAI_Laughlin_Certificate_computeLDL_23_2_9_s50
import Theorems.hex_1e.hex_e4.Thm_OAI_Laughlin_Certificate_computeLDL_23_3_0_s50
import Theorems.hex_c3.hex_d4.Thm_OAI_Laughlin_Certificate_computeLDL_23_3_10_s50
import Theorems.hex_68.hex_51.Thm_OAI_Laughlin_Certificate_computeLDL_23_3_11_s50
import Theorems.hex_bb.hex_3f.Thm_OAI_Laughlin_Certificate_computeLDL_23_3_1_s50
import Theorems.hex_2d.hex_a6.Thm_OAI_Laughlin_Certificate_computeLDL_23_3_2_s50
import Theorems.hex_e1.hex_6d.Thm_OAI_Laughlin_Certificate_computeLDL_23_3_3_s50
import Theorems.hex_7c.hex_6c.Thm_OAI_Laughlin_Certificate_computeLDL_23_3_4_s50
import Theorems.hex_85.hex_61.Thm_OAI_Laughlin_Certificate_computeLDL_23_3_5_s50
import Theorems.hex_73.hex_31.Thm_OAI_Laughlin_Certificate_computeLDL_23_3_6_s50
import Theorems.hex_da.hex_7f.Thm_OAI_Laughlin_Certificate_computeLDL_23_3_7_s50
import Theorems.hex_d1.hex_6c.Thm_OAI_Laughlin_Certificate_computeLDL_23_3_8_s50
import Theorems.hex_32.hex_09.Thm_OAI_Laughlin_Certificate_computeLDL_23_3_9_s50
import Theorems.hex_73.hex_09.Thm_OAI_Laughlin_Certificate_computeLDL_23_4_0_s50
import Theorems.hex_33.hex_b5.Thm_OAI_Laughlin_Certificate_computeLDL_23_4_10_s50
import Theorems.hex_f6.hex_34.Thm_OAI_Laughlin_Certificate_computeLDL_23_4_11_s50
import Theorems.hex_ab.hex_ba.Thm_OAI_Laughlin_Certificate_computeLDL_23_4_1_s50
import Theorems.hex_b8.hex_92.Thm_OAI_Laughlin_Certificate_computeLDL_23_4_2_s50
import Theorems.hex_a0.hex_b0.Thm_OAI_Laughlin_Certificate_computeLDL_23_4_3_s50
import Theorems.hex_e9.hex_b1.Thm_OAI_Laughlin_Certificate_computeLDL_23_4_4_s50
import Theorems.hex_b7.hex_88.Thm_OAI_Laughlin_Certificate_computeLDL_23_4_5_s50
import Theorems.hex_8e.hex_fa.Thm_OAI_Laughlin_Certificate_computeLDL_23_4_6_s50
import Theorems.hex_26.hex_a5.Thm_OAI_Laughlin_Certificate_computeLDL_23_4_7_s50
import Theorems.hex_90.hex_36.Thm_OAI_Laughlin_Certificate_computeLDL_23_4_8_s50
import Theorems.hex_a5.hex_d7.Thm_OAI_Laughlin_Certificate_computeLDL_23_4_9_s50
import Theorems.hex_cc.hex_fc.Thm_OAI_Laughlin_Certificate_computeLDL_23_5_0_s50
import Theorems.hex_9c.hex_3d.Thm_OAI_Laughlin_Certificate_computeLDL_23_5_10_s50
import Theorems.hex_d1.hex_a7.Thm_OAI_Laughlin_Certificate_computeLDL_23_5_11_s50
import Theorems.hex_2d.hex_5f.Thm_OAI_Laughlin_Certificate_computeLDL_23_5_1_s50
import Theorems.hex_38.hex_11.Thm_OAI_Laughlin_Certificate_computeLDL_23_5_2_s50
import Theorems.hex_64.hex_f0.Thm_OAI_Laughlin_Certificate_computeLDL_23_5_3_s50
import Theorems.hex_08.hex_1e.Thm_OAI_Laughlin_Certificate_computeLDL_23_5_4_s50
import Theorems.hex_58.hex_0a.Thm_OAI_Laughlin_Certificate_computeLDL_23_5_5_s50
import Theorems.hex_c0.hex_11.Thm_OAI_Laughlin_Certificate_computeLDL_23_5_6_s50
import Theorems.hex_b3.hex_e1.Thm_OAI_Laughlin_Certificate_computeLDL_23_5_7_s50
import Theorems.hex_cc.hex_02.Thm_OAI_Laughlin_Certificate_computeLDL_23_5_8_s50
import Theorems.hex_39.hex_76.Thm_OAI_Laughlin_Certificate_computeLDL_23_5_9_s50
import Theorems.hex_4a.hex_58.Thm_OAI_Laughlin_Certificate_computeLDL_23_6_0_s50
import Theorems.hex_41.hex_75.Thm_OAI_Laughlin_Certificate_computeLDL_23_6_10_s50
import Theorems.hex_61.hex_08.Thm_OAI_Laughlin_Certificate_computeLDL_23_6_11_s50
import Theorems.hex_b1.hex_d4.Thm_OAI_Laughlin_Certificate_computeLDL_23_6_1_s50
import Theorems.hex_c8.hex_cb.Thm_OAI_Laughlin_Certificate_computeLDL_23_6_2_s50
import Theorems.hex_43.hex_11.Thm_OAI_Laughlin_Certificate_computeLDL_23_6_3_s50
import Theorems.hex_bb.hex_97.Thm_OAI_Laughlin_Certificate_computeLDL_23_6_4_s50
import Theorems.hex_27.hex_92.Thm_OAI_Laughlin_Certificate_computeLDL_23_6_5_s50
import Theorems.hex_de.hex_e7.Thm_OAI_Laughlin_Certificate_computeLDL_23_6_6_s50
import Theorems.hex_91.hex_42.Thm_OAI_Laughlin_Certificate_computeLDL_23_6_7_s50
import Theorems.hex_7b.hex_b0.Thm_OAI_Laughlin_Certificate_computeLDL_23_6_8_s50
import Theorems.hex_3c.hex_bd.Thm_OAI_Laughlin_Certificate_computeLDL_23_6_9_s50
import Theorems.hex_07.hex_39.Thm_OAI_Laughlin_Certificate_computeLDL_23_7_0_s50
import Theorems.hex_24.hex_e9.Thm_OAI_Laughlin_Certificate_computeLDL_23_7_10_s50
import Theorems.hex_f1.hex_55.Thm_OAI_Laughlin_Certificate_computeLDL_23_7_11_s50
import Theorems.hex_c3.hex_14.Thm_OAI_Laughlin_Certificate_computeLDL_23_7_1_s50
import Theorems.hex_37.hex_ff.Thm_OAI_Laughlin_Certificate_computeLDL_23_7_2_s50
import Theorems.hex_fc.hex_50.Thm_OAI_Laughlin_Certificate_computeLDL_23_7_3_s50
import Theorems.hex_22.hex_9e.Thm_OAI_Laughlin_Certificate_computeLDL_23_7_4_s50
import Theorems.hex_e3.hex_3e.Thm_OAI_Laughlin_Certificate_computeLDL_23_7_5_s50
import Theorems.hex_d3.hex_d9.Thm_OAI_Laughlin_Certificate_computeLDL_23_7_6_s50
import Theorems.hex_08.hex_24.Thm_OAI_Laughlin_Certificate_computeLDL_23_7_7_s50
import Theorems.hex_7e.hex_1a.Thm_OAI_Laughlin_Certificate_computeLDL_23_7_8_s50
import Theorems.hex_da.hex_fc.Thm_OAI_Laughlin_Certificate_computeLDL_23_7_9_s50
import Theorems.hex_f9.hex_cc.Thm_OAI_Laughlin_Certificate_computeLDL_23_8_0_s50
import Theorems.hex_68.hex_86.Thm_OAI_Laughlin_Certificate_computeLDL_23_8_10_s50
import Theorems.hex_0b.hex_88.Thm_OAI_Laughlin_Certificate_computeLDL_23_8_11_s50
import Theorems.hex_ca.hex_b8.Thm_OAI_Laughlin_Certificate_computeLDL_23_8_1_s50
import Theorems.hex_aa.hex_3a.Thm_OAI_Laughlin_Certificate_computeLDL_23_8_2_s50
import Theorems.hex_95.hex_b1.Thm_OAI_Laughlin_Certificate_computeLDL_23_8_3_s50
import Theorems.hex_8e.hex_b1.Thm_OAI_Laughlin_Certificate_computeLDL_23_8_4_s50
import Theorems.hex_cc.hex_dd.Thm_OAI_Laughlin_Certificate_computeLDL_23_8_5_s50
import Theorems.hex_fa.hex_b9.Thm_OAI_Laughlin_Certificate_computeLDL_23_8_6_s50
import Theorems.hex_35.hex_06.Thm_OAI_Laughlin_Certificate_computeLDL_23_8_7_s50
import Theorems.hex_46.hex_a6.Thm_OAI_Laughlin_Certificate_computeLDL_23_8_8_s50
import Theorems.hex_ad.hex_59.Thm_OAI_Laughlin_Certificate_computeLDL_23_8_9_s50
import Theorems.hex_4c.hex_94.Thm_OAI_Laughlin_Certificate_computeLDL_23_9_0_s50
import Theorems.hex_8e.hex_10.Thm_OAI_Laughlin_Certificate_computeLDL_23_9_10_s50
import Theorems.hex_7d.hex_35.Thm_OAI_Laughlin_Certificate_computeLDL_23_9_11_s50
import Theorems.hex_be.hex_cf.Thm_OAI_Laughlin_Certificate_computeLDL_23_9_1_s50
import Theorems.hex_08.hex_02.Thm_OAI_Laughlin_Certificate_computeLDL_23_9_2_s50
import Theorems.hex_09.hex_d3.Thm_OAI_Laughlin_Certificate_computeLDL_23_9_3_s50
import Theorems.hex_78.hex_72.Thm_OAI_Laughlin_Certificate_computeLDL_23_9_4_s50
import Theorems.hex_e6.hex_58.Thm_OAI_Laughlin_Certificate_computeLDL_23_9_5_s50
import Theorems.hex_09.hex_0e.Thm_OAI_Laughlin_Certificate_computeLDL_23_9_6_s50
import Theorems.hex_96.hex_c3.Thm_OAI_Laughlin_Certificate_computeLDL_23_9_7_s50
import Theorems.hex_38.hex_0a.Thm_OAI_Laughlin_Certificate_computeLDL_23_9_8_s50
import Theorems.hex_3b.hex_3d.Thm_OAI_Laughlin_Certificate_computeLDL_23_9_9_s50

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
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL00Batch23
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_23_0_0 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 0 0 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 0 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_0_1 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 0 1 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 0 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_0_2 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 0 2 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 0 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_0_3 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 0 3 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 0 3 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_0_4 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 0 4 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 0 4 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_0_5 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 0 5 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 0 5 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_0_6 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 0 6 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 0 6 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_0_7 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 0 7 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 0 7 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_0_8 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 0 8 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 0 8 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_0_9 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 0 9 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 0 9 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL01Batch23
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_23_1_0 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 1 0 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 1 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_1_1 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 1 1 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 1 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_1_2 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 1 2 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 1 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_1_3 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 1 3 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 1 3 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_1_4 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 1 4 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 1 4 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_1_5 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 1 5 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 1 5 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_1_6 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 1 6 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 1 6 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_1_7 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 1 7 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 1 7 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_1_8 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 1 8 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 1 8 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_1_9 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 1 9 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 1 9 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL02Batch23
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_23_2_0 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 2 0 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 2 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_2_1 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 2 1 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 2 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_23_2_2 : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 2 2 =
    (lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose) 2 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_LDLData23
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem candidateLDL_23_s50_oai : MatrixCompute.compressed 23 candidateY_23 candidateZ_23 =
    lower_23 * Matrix.diagonal pivots_23 * lower_23.transpose := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact computeLDL_23_0_0
  · exact computeLDL_23_0_1
  · exact computeLDL_23_0_2
  · exact computeLDL_23_0_3
  · exact computeLDL_23_0_4
  · exact computeLDL_23_0_5
  · exact computeLDL_23_0_6
  · exact computeLDL_23_0_7
  · exact computeLDL_23_0_8
  · exact computeLDL_23_0_9
  · exact computeLDL_23_0_10_s50
  · exact computeLDL_23_0_11_s50
  · exact computeLDL_23_1_0
  · exact computeLDL_23_1_1
  · exact computeLDL_23_1_2
  · exact computeLDL_23_1_3
  · exact computeLDL_23_1_4
  · exact computeLDL_23_1_5
  · exact computeLDL_23_1_6
  · exact computeLDL_23_1_7
  · exact computeLDL_23_1_8
  · exact computeLDL_23_1_9
  · exact computeLDL_23_1_10_s50
  · exact computeLDL_23_1_11_s50
  · exact computeLDL_23_2_0
  · exact computeLDL_23_2_1
  · exact computeLDL_23_2_2
  · exact computeLDL_23_2_3_s50
  · exact computeLDL_23_2_4_s50
  · exact computeLDL_23_2_5_s50
  · exact computeLDL_23_2_6_s50
  · exact computeLDL_23_2_7_s50
  · exact computeLDL_23_2_8_s50
  · exact computeLDL_23_2_9_s50
  · exact computeLDL_23_2_10_s50
  · exact computeLDL_23_2_11_s50
  · exact computeLDL_23_3_0_s50
  · exact computeLDL_23_3_1_s50
  · exact computeLDL_23_3_2_s50
  · exact computeLDL_23_3_3_s50
  · exact computeLDL_23_3_4_s50
  · exact computeLDL_23_3_5_s50
  · exact computeLDL_23_3_6_s50
  · exact computeLDL_23_3_7_s50
  · exact computeLDL_23_3_8_s50
  · exact computeLDL_23_3_9_s50
  · exact computeLDL_23_3_10_s50
  · exact computeLDL_23_3_11_s50
  · exact computeLDL_23_4_0_s50
  · exact computeLDL_23_4_1_s50
  · exact computeLDL_23_4_2_s50
  · exact computeLDL_23_4_3_s50
  · exact computeLDL_23_4_4_s50
  · exact computeLDL_23_4_5_s50
  · exact computeLDL_23_4_6_s50
  · exact computeLDL_23_4_7_s50
  · exact computeLDL_23_4_8_s50
  · exact computeLDL_23_4_9_s50
  · exact computeLDL_23_4_10_s50
  · exact computeLDL_23_4_11_s50
  · exact computeLDL_23_5_0_s50
  · exact computeLDL_23_5_1_s50
  · exact computeLDL_23_5_2_s50
  · exact computeLDL_23_5_3_s50
  · exact computeLDL_23_5_4_s50
  · exact computeLDL_23_5_5_s50
  · exact computeLDL_23_5_6_s50
  · exact computeLDL_23_5_7_s50
  · exact computeLDL_23_5_8_s50
  · exact computeLDL_23_5_9_s50
  · exact computeLDL_23_5_10_s50
  · exact computeLDL_23_5_11_s50
  · exact computeLDL_23_6_0_s50
  · exact computeLDL_23_6_1_s50
  · exact computeLDL_23_6_2_s50
  · exact computeLDL_23_6_3_s50
  · exact computeLDL_23_6_4_s50
  · exact computeLDL_23_6_5_s50
  · exact computeLDL_23_6_6_s50
  · exact computeLDL_23_6_7_s50
  · exact computeLDL_23_6_8_s50
  · exact computeLDL_23_6_9_s50
  · exact computeLDL_23_6_10_s50
  · exact computeLDL_23_6_11_s50
  · exact computeLDL_23_7_0_s50
  · exact computeLDL_23_7_1_s50
  · exact computeLDL_23_7_2_s50
  · exact computeLDL_23_7_3_s50
  · exact computeLDL_23_7_4_s50
  · exact computeLDL_23_7_5_s50
  · exact computeLDL_23_7_6_s50
  · exact computeLDL_23_7_7_s50
  · exact computeLDL_23_7_8_s50
  · exact computeLDL_23_7_9_s50
  · exact computeLDL_23_7_10_s50
  · exact computeLDL_23_7_11_s50
  · exact computeLDL_23_8_0_s50
  · exact computeLDL_23_8_1_s50
  · exact computeLDL_23_8_2_s50
  · exact computeLDL_23_8_3_s50
  · exact computeLDL_23_8_4_s50
  · exact computeLDL_23_8_5_s50
  · exact computeLDL_23_8_6_s50
  · exact computeLDL_23_8_7_s50
  · exact computeLDL_23_8_8_s50
  · exact computeLDL_23_8_9_s50
  · exact computeLDL_23_8_10_s50
  · exact computeLDL_23_8_11_s50
  · exact computeLDL_23_9_0_s50
  · exact computeLDL_23_9_1_s50
  · exact computeLDL_23_9_2_s50
  · exact computeLDL_23_9_3_s50
  · exact computeLDL_23_9_4_s50
  · exact computeLDL_23_9_5_s50
  · exact computeLDL_23_9_6_s50
  · exact computeLDL_23_9_7_s50
  · exact computeLDL_23_9_8_s50
  · exact computeLDL_23_9_9_s50
  · exact computeLDL_23_9_10_s50
  · exact computeLDL_23_9_11_s50
  · exact computeLDL_23_10_0_s50
  · exact computeLDL_23_10_1_s50
  · exact computeLDL_23_10_2_s50
  · exact computeLDL_23_10_3_s50
  · exact computeLDL_23_10_4_s50
  · exact computeLDL_23_10_5_s50
  · exact computeLDL_23_10_6_s50
  · exact computeLDL_23_10_7_s50
  · exact computeLDL_23_10_8_s50
  · exact computeLDL_23_10_9_s50
  · exact computeLDL_23_10_10_s50
  · exact computeLDL_23_10_11_s50
  · exact computeLDL_23_11_0_s50
  · exact computeLDL_23_11_1_s50
  · exact computeLDL_23_11_2_s50
  · exact computeLDL_23_11_3_s50
  · exact computeLDL_23_11_4_s50
  · exact computeLDL_23_11_5_s50
  · exact computeLDL_23_11_6_s50
  · exact computeLDL_23_11_7_s50
  · exact computeLDL_23_11_8_s50
  · exact computeLDL_23_11_9_s50
  · exact computeLDL_23_11_10_s50
  · exact computeLDL_23_11_11_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.candidateLDL_23_s50_oai := @OAI.Laughlin.Certificate.candidateLDL_23_s50_oai
