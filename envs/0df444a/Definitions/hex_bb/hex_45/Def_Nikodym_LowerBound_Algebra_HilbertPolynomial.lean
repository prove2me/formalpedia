-- Prove2me | Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
-- name    : Nikodym_LowerBound_Algebra_HilbertPolynomial
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:20:05.972066+00:00
-- url     : https://prove2.me/theorems/bb4598a7-0a71-5d05-9ed0-ab990fd112be
-- title:
--   Hilbert Polynomial
-- statement:
--   Definitions and structural lemmas for Hilbert Polynomial, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
namespace Nikodym.LowerBound
open Finset Polynomial Filter
def EventuallyPoly (h : ℕ → ℚ) : Prop :=
  ∃ p : Polynomial ℚ, ∀ᶠ t : ℕ in atTop, h t = p.eval (t : ℚ)
namespace EventuallyPoly
end EventuallyPoly
variable {N : ℕ}
def slice (S : Set (Fin (N + 1) → ℕ)) (j : ℕ) : Set (Fin N → ℕ) :=
  {a | Fin.snoc a j ∈ S}
variable {K : Type*} [Field K] {d : ℕ}
end Nikodym.LowerBound


