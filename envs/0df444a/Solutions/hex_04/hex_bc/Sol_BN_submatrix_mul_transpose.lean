-- Prove2me | solution 1 for BN.submatrix_mul_transpose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:29:00.559156+00:00
-- url     : https://prove2.me/submissions/fd021cfc-f575-4fed-80b3-ea9ceeda185f

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic

set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {r : ℕ}
    (X : Matrix ι (Fin 3) ℝ) (Y : Matrix κ (Fin 3) ℝ)
    (I : Fin r → ι) (J : Fin r → κ) :
    (X * Yᵀ).submatrix I J = X.submatrix I id * (Y.submatrix J id)ᵀ := by
  ext a b
  simp [submatrix_apply, mul_apply, transpose_apply]
end BN
