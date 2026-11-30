-- Prove2me | solution 1 for BN.hadamard_vecMulVec_eq_diagonal_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:42:34.211265+00:00
-- url     : https://prove2.me/submissions/ca9c9def-224b-4b08-8eea-09d3d9a9d8f8

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution [Fintype n] [DecidableEq n]
    (v : n → ℝ) (Y : Matrix n n ℝ) :
    vecMulVec v v ⊙ Y = diagonal v * Y * diagonal v := by
  ext i j
  simp [hadamard_apply, vecMulVec_apply, diagonal_mul, mul_diagonal]
  ring
end BN
