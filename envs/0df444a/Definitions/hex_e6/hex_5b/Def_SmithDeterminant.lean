-- Prove2me | Definitions.hex_e6.hex_5b.Def_SmithDeterminant
-- name    : SmithDeterminant
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T06:01:57.180596+00:00
-- url     : https://prove2.me/theorems/e65b1729-d4e0-5ac9-890a-75af8ec72dfb
-- title:
--   Smith Determinant
-- statement:
--   Definitions and structural lemmas for Smith Determinant, from Joel Cruz Cabrera (joelcanary/lean-theorems-around-millennium-problems; see pinned Apache-2.0 LICENSE)'s pinned Redheffer determinant identity and number-theoretic lemmas development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
set_option autoImplicit true
open Matrix Redheffer
namespace Smith
def smith (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j => (Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) : ℤ)
def diagPhi (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.diagonal (fun i => (Nat.totient ((i : ℕ) + 1) : ℤ))
def smithF (N : ℕ) (f : ℕ → ℤ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j => f (Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1))
def diagG (N : ℕ) (g : ℕ → ℤ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.diagonal (fun i => g ((i : ℕ) + 1))
end Smith


