-- Prove2me | solution 1 for Redheffer.zeta_blockTriangular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:06:58.406755+00:00
-- url     : https://prove2.me/submissions/6d073834-67d4-4362-9cb1-b7cf386386b2

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer

set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer
namespace Redheffer
theorem _root_.solution (N : ℕ) : (zeta N).BlockTriangular id := by
  intro i j hij
  simp only [zeta]
  rw [if_neg]
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  simp only [id] at hij
  omega
end Redheffer
