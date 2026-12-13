-- Prove2me | solution 2 for BN.posPart_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:49.307972+00:00
-- url     : https://prove2.me/submissions/84b18f0b-810c-4348-b66b-b6c8a14697e3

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
theorem solution (X : Matrix m n ℝ) (i : m) (j : n) :
    posPart X i j = max (X i j) 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold posPart; try unfold max; first | rfl | simp_all | ring | omega | grind | aesop)
