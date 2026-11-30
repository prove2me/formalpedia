-- Prove2me | solution 1 for BN.inner_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:36:48.521136+00:00
-- url     : https://prove2.me/submissions/99f11093-f51f-4ea8-a052-b5961c6c767d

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
variable [Fintype n]
namespace BN
theorem _root_.solution (B C : Matrix n n ℝ) : inner B C = inner C B := by
  simpa [inner, transpose_mul] using (trace_transpose (Bᵀ * C)).symm
end BN
