-- Prove2me | Definitions.hex_04.hex_ba.Def_RiemannRedheffer
-- name    : RiemannRedheffer
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T06:01:33.466161+00:00
-- url     : https://prove2.me/theorems/04ba748c-7269-5688-bcc3-7d4506c6d716
-- title:
--   Riemann Redheffer
-- statement:
--   Definitions and structural lemmas for Riemann Redheffer, from Joel Cruz Cabrera (joelcanary/lean-theorems-around-millennium-problems; see pinned Apache-2.0 LICENSE)'s pinned Redheffer determinant identity and number-theoretic lemmas development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
namespace Redheffer
def zeta (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j => if (i : ℕ) + 1 ∣ (j : ℕ) + 1 then 1 else 0
def redheffer (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j => if (j : ℕ) = 0 ∨ (i : ℕ) + 1 ∣ (j : ℕ) + 1 then 1 else 0
def mertens (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, (μ k : ℤ)
def murow (N : ℕ) : Fin (N + 1) → ℤ := fun i => (μ ((i : ℕ) + 1) : ℤ)
def mertens_pesada (n : ℕ) : ℤ := ∑ j ∈ Finset.range n, ((j : ℤ) + 1) * (μ (j + 1) : ℤ)
end Redheffer


