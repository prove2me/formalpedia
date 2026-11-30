-- Prove2me | Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
-- name    : BN_Basic_Inner
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:53:38.790111+00:00
-- url     : https://prove2.me/theorems/1d37c840-ca1a-583e-995f-9db6b21fca1f
-- title:
--   Inner
-- statement:
--   Definitions and structural lemmas for Inner, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
set_option autoImplicit true
namespace BN
open Matrix
open scoped Matrix
variable {m n : Type*}
def inner [Fintype n] (B C : Matrix n n ℝ) : ℝ :=
  (Bᵀ * C).trace
section Inner
variable [Fintype n]
end Inner
def posPart (X : Matrix m n ℝ) : Matrix m n ℝ :=
  of fun i j => max (X i j) 0
def e [DecidableEq n] (k : n) : n → ℝ :=
  Pi.single k 1
end BN


