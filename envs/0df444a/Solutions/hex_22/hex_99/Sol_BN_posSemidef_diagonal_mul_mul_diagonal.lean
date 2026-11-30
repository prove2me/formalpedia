-- Prove2me | solution 1 for BN.posSemidef_diagonal_mul_mul_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:43:33.729418+00:00
-- url     : https://prove2.me/submissions/f553accc-3778-4931-85ca-0000dc92a7dd

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℝ} (hY : Y.PosSemidef) (v : n → ℝ) :
    (diagonal v * Y * diagonal v).PosSemidef := by
  have h := hY.mul_mul_conjTranspose_same (diagonal v)
  rwa [conjTranspose_eq_transpose_of_trivial, diagonal_transpose] at h
end BN
