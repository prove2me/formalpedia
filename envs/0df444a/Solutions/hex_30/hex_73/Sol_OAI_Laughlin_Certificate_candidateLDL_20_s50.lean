-- Prove2me | solution 1 for OAI.Laughlin.Certificate.candidateLDL_20_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T23:36:58.646621+00:00
-- url     : https://prove2.me/submissions/e18e4b0a-0018-4fb5-8d6e-66bfe3aad7ff

import Mathlib
import Definitions.hex_53.hex_36.Def_OAIQ050L000
import Definitions.hex_ba.hex_e5.Def_OAIQ050L002
import Definitions.hex_51.hex_5f.Def_OAIQ050L003
import Definitions.hex_3e.hex_2c.Def_OAIQ050L004
import Definitions.hex_cd.hex_83.Def_OAIQ050L005
import Theorems.hex_d3.hex_3e.Thm_OAI_Laughlin_Certificate_computeLDL_20_1_9_s50
import Theorems.hex_58.hex_eb.Thm_OAI_Laughlin_Certificate_computeLDL_20_2_0_s50
import Theorems.hex_91.hex_85.Thm_OAI_Laughlin_Certificate_computeLDL_20_2_1_s50
import Theorems.hex_22.hex_92.Thm_OAI_Laughlin_Certificate_computeLDL_20_2_2_s50
import Theorems.hex_e2.hex_bf.Thm_OAI_Laughlin_Certificate_computeLDL_20_2_3_s50
import Theorems.hex_7f.hex_1f.Thm_OAI_Laughlin_Certificate_computeLDL_20_2_4_s50
import Theorems.hex_d6.hex_91.Thm_OAI_Laughlin_Certificate_computeLDL_20_2_5_s50
import Theorems.hex_39.hex_87.Thm_OAI_Laughlin_Certificate_computeLDL_20_2_6_s50
import Theorems.hex_48.hex_57.Thm_OAI_Laughlin_Certificate_computeLDL_20_2_7_s50
import Theorems.hex_3f.hex_81.Thm_OAI_Laughlin_Certificate_computeLDL_20_2_8_s50
import Theorems.hex_c7.hex_c3.Thm_OAI_Laughlin_Certificate_computeLDL_20_2_9_s50
import Theorems.hex_7f.hex_0e.Thm_OAI_Laughlin_Certificate_computeLDL_20_3_0_s50
import Theorems.hex_c2.hex_f1.Thm_OAI_Laughlin_Certificate_computeLDL_20_3_1_s50
import Theorems.hex_80.hex_c9.Thm_OAI_Laughlin_Certificate_computeLDL_20_3_2_s50
import Theorems.hex_39.hex_65.Thm_OAI_Laughlin_Certificate_computeLDL_20_3_3_s50
import Theorems.hex_3e.hex_31.Thm_OAI_Laughlin_Certificate_computeLDL_20_3_4_s50
import Theorems.hex_4c.hex_0a.Thm_OAI_Laughlin_Certificate_computeLDL_20_3_5_s50
import Theorems.hex_8b.hex_c9.Thm_OAI_Laughlin_Certificate_computeLDL_20_3_6_s50
import Theorems.hex_bd.hex_57.Thm_OAI_Laughlin_Certificate_computeLDL_20_3_7_s50
import Theorems.hex_e0.hex_7c.Thm_OAI_Laughlin_Certificate_computeLDL_20_3_8_s50
import Theorems.hex_c5.hex_0b.Thm_OAI_Laughlin_Certificate_computeLDL_20_3_9_s50
import Theorems.hex_1a.hex_01.Thm_OAI_Laughlin_Certificate_computeLDL_20_4_0_s50
import Theorems.hex_2e.hex_b5.Thm_OAI_Laughlin_Certificate_computeLDL_20_4_1_s50
import Theorems.hex_41.hex_7f.Thm_OAI_Laughlin_Certificate_computeLDL_20_4_2_s50
import Theorems.hex_2a.hex_f1.Thm_OAI_Laughlin_Certificate_computeLDL_20_4_3_s50
import Theorems.hex_a1.hex_0f.Thm_OAI_Laughlin_Certificate_computeLDL_20_4_4_s50
import Theorems.hex_65.hex_8c.Thm_OAI_Laughlin_Certificate_computeLDL_20_4_5_s50
import Theorems.hex_a2.hex_bc.Thm_OAI_Laughlin_Certificate_computeLDL_20_4_6_s50
import Theorems.hex_d9.hex_25.Thm_OAI_Laughlin_Certificate_computeLDL_20_4_7_s50
import Theorems.hex_49.hex_5a.Thm_OAI_Laughlin_Certificate_computeLDL_20_4_8_s50
import Theorems.hex_40.hex_16.Thm_OAI_Laughlin_Certificate_computeLDL_20_4_9_s50
import Theorems.hex_88.hex_6f.Thm_OAI_Laughlin_Certificate_computeLDL_20_5_0_s50
import Theorems.hex_67.hex_98.Thm_OAI_Laughlin_Certificate_computeLDL_20_5_1_s50
import Theorems.hex_ae.hex_8b.Thm_OAI_Laughlin_Certificate_computeLDL_20_5_2_s50
import Theorems.hex_59.hex_6d.Thm_OAI_Laughlin_Certificate_computeLDL_20_5_3_s50
import Theorems.hex_02.hex_bc.Thm_OAI_Laughlin_Certificate_computeLDL_20_5_4_s50
import Theorems.hex_14.hex_55.Thm_OAI_Laughlin_Certificate_computeLDL_20_5_5_s50
import Theorems.hex_43.hex_2c.Thm_OAI_Laughlin_Certificate_computeLDL_20_5_6_s50
import Theorems.hex_23.hex_ba.Thm_OAI_Laughlin_Certificate_computeLDL_20_5_7_s50
import Theorems.hex_a5.hex_a0.Thm_OAI_Laughlin_Certificate_computeLDL_20_5_8_s50
import Theorems.hex_e5.hex_a3.Thm_OAI_Laughlin_Certificate_computeLDL_20_5_9_s50
import Theorems.hex_ec.hex_fb.Thm_OAI_Laughlin_Certificate_computeLDL_20_6_0_s50
import Theorems.hex_76.hex_fb.Thm_OAI_Laughlin_Certificate_computeLDL_20_6_1_s50
import Theorems.hex_3d.hex_70.Thm_OAI_Laughlin_Certificate_computeLDL_20_6_2_s50
import Theorems.hex_93.hex_ba.Thm_OAI_Laughlin_Certificate_computeLDL_20_6_3_s50
import Theorems.hex_f6.hex_1e.Thm_OAI_Laughlin_Certificate_computeLDL_20_6_4_s50
import Theorems.hex_31.hex_c4.Thm_OAI_Laughlin_Certificate_computeLDL_20_6_5_s50
import Theorems.hex_dc.hex_8d.Thm_OAI_Laughlin_Certificate_computeLDL_20_6_6_s50
import Theorems.hex_57.hex_b5.Thm_OAI_Laughlin_Certificate_computeLDL_20_6_7_s50
import Theorems.hex_d4.hex_81.Thm_OAI_Laughlin_Certificate_computeLDL_20_6_8_s50
import Theorems.hex_58.hex_5f.Thm_OAI_Laughlin_Certificate_computeLDL_20_6_9_s50
import Theorems.hex_fe.hex_b1.Thm_OAI_Laughlin_Certificate_computeLDL_20_7_0_s50
import Theorems.hex_21.hex_2b.Thm_OAI_Laughlin_Certificate_computeLDL_20_7_1_s50
import Theorems.hex_04.hex_01.Thm_OAI_Laughlin_Certificate_computeLDL_20_7_2_s50
import Theorems.hex_8e.hex_a4.Thm_OAI_Laughlin_Certificate_computeLDL_20_7_3_s50
import Theorems.hex_3b.hex_00.Thm_OAI_Laughlin_Certificate_computeLDL_20_7_4_s50
import Theorems.hex_02.hex_79.Thm_OAI_Laughlin_Certificate_computeLDL_20_7_5_s50
import Theorems.hex_31.hex_d9.Thm_OAI_Laughlin_Certificate_computeLDL_20_7_6_s50
import Theorems.hex_dd.hex_2c.Thm_OAI_Laughlin_Certificate_computeLDL_20_7_7_s50
import Theorems.hex_5a.hex_a6.Thm_OAI_Laughlin_Certificate_computeLDL_20_7_8_s50
import Theorems.hex_ef.hex_0d.Thm_OAI_Laughlin_Certificate_computeLDL_20_7_9_s50
import Theorems.hex_f1.hex_9f.Thm_OAI_Laughlin_Certificate_computeLDL_20_8_0_s50
import Theorems.hex_1d.hex_31.Thm_OAI_Laughlin_Certificate_computeLDL_20_8_1_s50
import Theorems.hex_cc.hex_4d.Thm_OAI_Laughlin_Certificate_computeLDL_20_8_2_s50
import Theorems.hex_64.hex_44.Thm_OAI_Laughlin_Certificate_computeLDL_20_8_3_s50
import Theorems.hex_b0.hex_40.Thm_OAI_Laughlin_Certificate_computeLDL_20_8_4_s50
import Theorems.hex_fd.hex_8b.Thm_OAI_Laughlin_Certificate_computeLDL_20_8_5_s50
import Theorems.hex_87.hex_44.Thm_OAI_Laughlin_Certificate_computeLDL_20_8_6_s50
import Theorems.hex_c1.hex_e7.Thm_OAI_Laughlin_Certificate_computeLDL_20_8_7_s50
import Theorems.hex_8d.hex_09.Thm_OAI_Laughlin_Certificate_computeLDL_20_8_8_s50
import Theorems.hex_aa.hex_f4.Thm_OAI_Laughlin_Certificate_computeLDL_20_8_9_s50
import Theorems.hex_a2.hex_cb.Thm_OAI_Laughlin_Certificate_computeLDL_20_9_0_s50
import Theorems.hex_e6.hex_d1.Thm_OAI_Laughlin_Certificate_computeLDL_20_9_1_s50
import Theorems.hex_9b.hex_47.Thm_OAI_Laughlin_Certificate_computeLDL_20_9_2_s50
import Theorems.hex_28.hex_ae.Thm_OAI_Laughlin_Certificate_computeLDL_20_9_3_s50
import Theorems.hex_db.hex_9d.Thm_OAI_Laughlin_Certificate_computeLDL_20_9_4_s50
import Theorems.hex_b2.hex_74.Thm_OAI_Laughlin_Certificate_computeLDL_20_9_5_s50
import Theorems.hex_42.hex_de.Thm_OAI_Laughlin_Certificate_computeLDL_20_9_6_s50
import Theorems.hex_de.hex_4c.Thm_OAI_Laughlin_Certificate_computeLDL_20_9_7_s50
import Theorems.hex_48.hex_b3.Thm_OAI_Laughlin_Certificate_computeLDL_20_9_8_s50
import Theorems.hex_b8.hex_3e.Thm_OAI_Laughlin_Certificate_computeLDL_20_9_9_s50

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
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL00Batch20
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_20_0_0 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 0 0 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 0 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_0_1 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 0 1 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 0 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_0_2 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 0 2 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 0 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_0_3 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 0 3 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 0 3 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_0_4 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 0 4 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 0 4 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_0_5 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 0 5 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 0 5 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_0_6 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 0 6 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 0 6 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_0_7 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 0 7 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 0 7 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_0_8 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 0 8 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 0 8 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_0_9 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 0 9 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 0 9 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL01Batch20
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_20_1_0 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 1 0 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 1 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_1_1 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 1 1 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 1 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_1_2 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 1 2 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 1 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_1_3 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 1 3 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 1 3 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_1_4 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 1 4 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 1 4 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_1_5 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 1 5 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 1 5 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_1_6 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 1 6 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 1 6 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_1_7 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 1 7 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 1 7 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_20_1_8 : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 1 8 =
    (lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose) 1 8 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_LDLData20
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem candidateLDL_20_s50_oai : MatrixCompute.compressed 20 candidateY_20 candidateZ_20 =
    lower_20 * Matrix.diagonal pivots_20 * lower_20.transpose := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact computeLDL_20_0_0
  · exact computeLDL_20_0_1
  · exact computeLDL_20_0_2
  · exact computeLDL_20_0_3
  · exact computeLDL_20_0_4
  · exact computeLDL_20_0_5
  · exact computeLDL_20_0_6
  · exact computeLDL_20_0_7
  · exact computeLDL_20_0_8
  · exact computeLDL_20_0_9
  · exact computeLDL_20_1_0
  · exact computeLDL_20_1_1
  · exact computeLDL_20_1_2
  · exact computeLDL_20_1_3
  · exact computeLDL_20_1_4
  · exact computeLDL_20_1_5
  · exact computeLDL_20_1_6
  · exact computeLDL_20_1_7
  · exact computeLDL_20_1_8
  · exact computeLDL_20_1_9_s50
  · exact computeLDL_20_2_0_s50
  · exact computeLDL_20_2_1_s50
  · exact computeLDL_20_2_2_s50
  · exact computeLDL_20_2_3_s50
  · exact computeLDL_20_2_4_s50
  · exact computeLDL_20_2_5_s50
  · exact computeLDL_20_2_6_s50
  · exact computeLDL_20_2_7_s50
  · exact computeLDL_20_2_8_s50
  · exact computeLDL_20_2_9_s50
  · exact computeLDL_20_3_0_s50
  · exact computeLDL_20_3_1_s50
  · exact computeLDL_20_3_2_s50
  · exact computeLDL_20_3_3_s50
  · exact computeLDL_20_3_4_s50
  · exact computeLDL_20_3_5_s50
  · exact computeLDL_20_3_6_s50
  · exact computeLDL_20_3_7_s50
  · exact computeLDL_20_3_8_s50
  · exact computeLDL_20_3_9_s50
  · exact computeLDL_20_4_0_s50
  · exact computeLDL_20_4_1_s50
  · exact computeLDL_20_4_2_s50
  · exact computeLDL_20_4_3_s50
  · exact computeLDL_20_4_4_s50
  · exact computeLDL_20_4_5_s50
  · exact computeLDL_20_4_6_s50
  · exact computeLDL_20_4_7_s50
  · exact computeLDL_20_4_8_s50
  · exact computeLDL_20_4_9_s50
  · exact computeLDL_20_5_0_s50
  · exact computeLDL_20_5_1_s50
  · exact computeLDL_20_5_2_s50
  · exact computeLDL_20_5_3_s50
  · exact computeLDL_20_5_4_s50
  · exact computeLDL_20_5_5_s50
  · exact computeLDL_20_5_6_s50
  · exact computeLDL_20_5_7_s50
  · exact computeLDL_20_5_8_s50
  · exact computeLDL_20_5_9_s50
  · exact computeLDL_20_6_0_s50
  · exact computeLDL_20_6_1_s50
  · exact computeLDL_20_6_2_s50
  · exact computeLDL_20_6_3_s50
  · exact computeLDL_20_6_4_s50
  · exact computeLDL_20_6_5_s50
  · exact computeLDL_20_6_6_s50
  · exact computeLDL_20_6_7_s50
  · exact computeLDL_20_6_8_s50
  · exact computeLDL_20_6_9_s50
  · exact computeLDL_20_7_0_s50
  · exact computeLDL_20_7_1_s50
  · exact computeLDL_20_7_2_s50
  · exact computeLDL_20_7_3_s50
  · exact computeLDL_20_7_4_s50
  · exact computeLDL_20_7_5_s50
  · exact computeLDL_20_7_6_s50
  · exact computeLDL_20_7_7_s50
  · exact computeLDL_20_7_8_s50
  · exact computeLDL_20_7_9_s50
  · exact computeLDL_20_8_0_s50
  · exact computeLDL_20_8_1_s50
  · exact computeLDL_20_8_2_s50
  · exact computeLDL_20_8_3_s50
  · exact computeLDL_20_8_4_s50
  · exact computeLDL_20_8_5_s50
  · exact computeLDL_20_8_6_s50
  · exact computeLDL_20_8_7_s50
  · exact computeLDL_20_8_8_s50
  · exact computeLDL_20_8_9_s50
  · exact computeLDL_20_9_0_s50
  · exact computeLDL_20_9_1_s50
  · exact computeLDL_20_9_2_s50
  · exact computeLDL_20_9_3_s50
  · exact computeLDL_20_9_4_s50
  · exact computeLDL_20_9_5_s50
  · exact computeLDL_20_9_6_s50
  · exact computeLDL_20_9_7_s50
  · exact computeLDL_20_9_8_s50
  · exact computeLDL_20_9_9_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.candidateLDL_20_s50_oai := @OAI.Laughlin.Certificate.candidateLDL_20_s50_oai
