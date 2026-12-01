-- Prove2me | solution 1 for KKPSpectral.BN.inner_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:47:33.799574+00:00
-- url     : https://prove2.me/submissions/b4c179e4-f078-44f2-ac69-53f7e412233e

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner

set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
variable [Fintype n]
namespace BN
theorem _root_.solution (B C : Matrix n n ℝ) :
    inner B C = ∑ i, ∑ j, B i j * C i j := by
  simp only [inner, trace, diag, mul_apply, transpose_apply]
  rw [Finset.sum_comm]
end BN
