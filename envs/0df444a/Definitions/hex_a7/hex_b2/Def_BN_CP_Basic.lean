-- Prove2me | Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
-- name    : BN_CP_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:53:33.289049+00:00
-- url     : https://prove2.me/theorems/a7b2666d-1731-5c8f-afd8-0f64ba6af97a
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
set_option autoImplicit true
open Matrix
namespace BN
variable {n : Type*} [Fintype n] [DecidableEq n]
def IsCompletelyPositive (C : Matrix n n ℝ) : Prop :=
  ∃ (q : ℕ) (p : Fin q → n → ℝ),
    (∀ a i, 0 ≤ p a i) ∧ C = ∑ a, vecMulVec (p a) (p a)
end BN


