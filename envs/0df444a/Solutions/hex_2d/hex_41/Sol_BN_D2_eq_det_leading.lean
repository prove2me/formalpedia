-- Prove2me | solution 1 for BN.D2_eq_det_leading
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:26:06.039034+00:00
-- url     : https://prove2.me/submissions/34a192e2-32f6-4e9b-9e20-9452ba2e7567

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_21.hex_ce.Thm_P2M_BN___00_6cb26900b0d2
import Theorems.hex_74.hex_ef.Thm_P2M_BN___11_651df7ec79ef
import Theorems.hex_fa.hex_77.Thm_P2M_BN___01_2071474d586f
import Theorems.hex_16.hex_b6.Thm_P2M_BN___10_31fa46cf0d1f
attribute [local simp] BN.v_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution :
    D2 t q = ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc).det := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have c0 : Fin.castSucc (0 : Fin 2) = 0 := rfl
  have c1 : Fin.castSucc (1 : Fin 2) = 1 := rfl
  have hprod :
      (-Real.sqrt 2 * m t q 1) * (-Real.sqrt 2 * m t q 1) = 2 * m t q 1 ^ 2 := by
    calc
      (-Real.sqrt 2 * m t q 1) * (-Real.sqrt 2 * m t q 1)
          = Real.sqrt 2 * m t q 1 * (Real.sqrt 2 * m t q 1) := by ring
      _ = Real.sqrt 2 * Real.sqrt 2 * (m t q 1 * m t q 1) := by ring
      _ = 2 * m t q 1 ^ 2 := by simp [hsq, sq]
  rw [det_fin_two]
  simp only [submatrix_apply, c0, c1, 𝒜_00, 𝒜_11, 𝒜_01, 𝒜_10, D2, hprod]
end BN
