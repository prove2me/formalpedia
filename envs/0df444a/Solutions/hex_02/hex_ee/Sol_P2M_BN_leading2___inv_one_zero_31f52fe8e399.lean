-- Prove2me | solution 1 for P2M_BN_leading2___inv_one_zero_31f52fe8e399
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:15:18.121671+00:00
-- url     : https://prove2.me/submissions/7bb3e553-e236-4eb7-a1a2-5797eabd6e5a

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_2d.hex_41.Thm_BN_D2_eq_det_leading
import Theorems.hex_07.hex_88.Thm_BN_D2_pos
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_16.hex_b6.Thm_P2M_BN___10_31fa46cf0d1f
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (hq : ∀ i, 0 < q i) :
    ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 0 =
      Real.sqrt 2 * m t q 1 / D2 t q := by
  have hD : D2 t q ≠ 0 := (D2_pos t q hq).ne'
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
  rw [← D2_eq_det_leading, adjugate_fin_two]
  simp [submatrix_apply, 𝒜_10]
  field_simp [hD]
end BN
