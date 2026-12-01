-- Prove2me | solution 1 for Smith.det_diagPhi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:07:51.409491+00:00
-- url     : https://prove2.me/submissions/bb3cb408-e5e1-4dd6-98bc-60296e919fbb

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant

set_option autoImplicit true
open Matrix Redheffer
open Smith
namespace Smith
theorem _root_.solution (N : ℕ) :
    (diagPhi N).det = ∏ i : Fin N, (Nat.totient ((i : ℕ) + 1) : ℤ) := by
  unfold diagPhi; exact Matrix.det_diagonal
end Smith
