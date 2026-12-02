-- Prove2me | Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
-- name    : SquareMaximality_Geometry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:54:25.813802+00:00
-- url     : https://prove2.me/theorems/ebb623c8-7cb3-57fa-8b97-be6c7e600e9c
-- title:
--   Geometry
-- statement:
--   Definitions and structural lemmas for Geometry, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Geometry.lean

import Mathlib
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
abbrev Point := ℤ × ℤ
noncomputable def rectangle (a b : ℤ) (r s : ℕ) : Finset Point :=
  (Finset.Ico a (a + r)).product (Finset.Ico b (b + s))
def IsRectHull (S : Finset Point) (a b : ℤ) (r s : ℕ) : Prop :=
  0 < r ∧
  0 < s ∧
  S ⊆ rectangle a b r s ∧
  (∃ p ∈ S, p.1 = a) ∧
  (∃ p ∈ S, p.1 = a + r - 1) ∧
  (∃ p ∈ S, p.2 = b) ∧
  (∃ p ∈ S, p.2 = b + s - 1)
def IsLatticeSquare (S : Finset Point) (n : ℕ) : Prop :=
  ∃ a b : ℤ, S = rectangle a b n n
end SquareMaximality


