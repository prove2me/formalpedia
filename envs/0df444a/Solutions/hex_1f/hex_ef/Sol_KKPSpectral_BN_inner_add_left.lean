-- Prove2me | solution 1 for KKPSpectral.BN.inner_add_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:47:54.310838+00:00
-- url     : https://prove2.me/submissions/a5082916-dccb-4f93-867d-f7cbc29bf5da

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
theorem _root_.solution (B₁ B₂ C : Matrix n n ℝ) :
    inner (B₁ + B₂) C = inner B₁ C + inner B₂ C := by
  simp [inner, transpose_add, add_mul, trace_add]
end BN
