-- Prove2me | Definitions.hex_a5.hex_f7.Def_SmithLCM
-- name    : SmithLCM
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T06:01:34.88952+00:00
-- url     : https://prove2.me/theorems/a5f72eb0-572e-5c09-8c7f-03e931fca925
-- title:
--   Smith LCM
-- statement:
--   Definitions and structural lemmas for Smith LCM, from Joel Cruz Cabrera (joelcanary/lean-theorems-around-millennium-problems; see pinned Apache-2.0 LICENSE)'s pinned Redheffer determinant identity and number-theoretic lemmas development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
set_option autoImplicit true
open Matrix
namespace SmithLCM
variable {R : Type*} [CommRing R]
def zetaR (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  fun i j => if (i : ℕ) + 1 ∣ (j : ℕ) + 1 then 1 else 0
def smithR (N : ℕ) (f : ℕ → R) : Matrix (Fin N) (Fin N) R :=
  fun i j => f (Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1))
def diagR (N : ℕ) (g : ℕ → R) : Matrix (Fin N) (Fin N) R :=
  Matrix.diagonal (fun i => g ((i : ℕ) + 1))
def lcmMat (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  fun i j => (Nat.lcm ((i : ℕ) + 1) ((j : ℕ) + 1) : ℚ)
def diagId (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.diagonal (fun i => (((i : ℕ) + 1 : ℕ) : ℚ))
noncomputable def gLcm (n : ℕ) : ℚ :=
  ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℚ) * (1 / x.2)
end SmithLCM


