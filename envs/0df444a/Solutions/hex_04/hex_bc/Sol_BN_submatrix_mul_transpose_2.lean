-- Prove2me | solution 2 for BN.submatrix_mul_transpose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:47:51.636477+00:00
-- url     : https://prove2.me/submissions/0a9a70b1-8ae0-473c-8fc2-9d30b48e0a38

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
theorem solution {r : ℕ}
    (X : Matrix ι (Fin 3) ℝ) (Y : Matrix κ (Fin 3) ℝ)
    (I : Fin r → ι) (J : Fin r → κ) :
    (X * Yᵀ).submatrix I J = X.submatrix I id * (Y.submatrix J id)ᵀ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
