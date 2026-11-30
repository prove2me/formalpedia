-- Prove2me | solution 1 for BN.IsTotallyNonneg.mul_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:02:07.188014+00:00
-- url     : https://prove2.me/submissions/2458e001-8411-4cb9-85bf-e0102c554963

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero


attribute [local simp] BN.cVec_zero
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two

set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
namespace IsTotallyNonneg
theorem _root_.solution {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι κ ℝ}
    (hA : IsTotallyNonneg A) {d : κ → ℝ} (hd : ∀ j, 0 ≤ d j) :
    IsTotallyNonneg (A * diagonal d) := by
  intro r I J hI hJ
  have hmat : (A * diagonal d).submatrix I J =
      A.submatrix I J * diagonal (d ∘ J) := by
    ext a b
    simp [submatrix_apply, mul_apply, diagonal_apply]
  rw [hmat, det_mul, det_diagonal]
  exact mul_nonneg (hA r I J hI hJ) (Finset.prod_nonneg fun _ _ ↦ hd _)
end IsTotallyNonneg
end BN
