-- Prove2me | solution 1 for BN.posPart_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:59:36.160054+00:00
-- url     : https://prove2.me/submissions/c393f109-c800-4cc3-afd0-33a5d597df1a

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
theorem _root_.solution (X : Matrix m n ℝ) (i : m) (j : n) :
    posPart X i j = max (X i j) 0 :=
  rfl
end BN
