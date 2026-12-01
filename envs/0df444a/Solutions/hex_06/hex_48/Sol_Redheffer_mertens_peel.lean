-- Prove2me | solution 1 for Redheffer.mertens_peel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:07:23.959907+00:00
-- url     : https://prove2.me/submissions/f53469ea-34da-44f1-844d-bbe290ee47c5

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
theorem _root_.solution (N : ℕ) : mertens (N + 1) = 1 + ∑ k ∈ Finset.Icc 2 (N + 1), (μ k : ℤ) := by
  unfold mertens
  rw [show Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.sum_insert (by simp)]
  norm_num [ArithmeticFunction.moebius_apply_one]
end Redheffer
