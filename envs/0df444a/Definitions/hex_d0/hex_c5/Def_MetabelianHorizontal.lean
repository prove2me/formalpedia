-- Prove2me | Definitions.hex_d0.hex_c5.Def_MetabelianHorizontal
-- name    : MetabelianHorizontal
-- status  : Definition
-- author  : @username
-- created : 2026-12-11T06:46:40.461178+00:00
-- url     : https://prove2.me/theorems/d0c527fd-2025-5ad7-872c-619327da7f9d
-- title:
--   Horizontal word balls and iterated logarithms
-- statement:
--   The horizontal word ball uses elements of the abelian normal subgroup of bounded ambient length as generators, with a separate word-length bound. The iterated base-two logarithm is the least height in the corresponding sequence of power towers starting at one.
-- source:
--   Hyperfiniteness of Borel actions of countable metabelian groups, supplied manuscript, December 11, 2026, SHA-256 57874532bb3baebb633302b9c9bb2a66fa75e867bc9d7c5650082c03001b2188, Section 3

import Definitions.hex_7e.hex_86.Def_MetabelianCells
import Mathlib.Order.ConditionallyCompleteLattice.Basic

set_option autoImplicit false

namespace MetabelianHyperfinite

/-- The power tower obtained by starting at one and repeatedly raising two to the previous power. -/
def binaryTower : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ binaryTower n

/-- The number of base-two logarithms required to get to a number at most one. -/
noncomputable def logStar (n : ℕ) : ℕ :=
  sInf {t | n ≤ binaryTower t}

/-- The word ball for the generators of `A` of ambient length at most `R`. -/
def horizontalWordBall {G : Type*} [Group G] (A : Subgroup G)
    (L : ProperIntegerLength G) (R M : ℕ) : Set G :=
  {g | ∃ w : List G, w.length ≤ M ∧ (∀ a ∈ w, a ∈ A ∧ a ∈ L.ball R) ∧ w.prod = g}

end MetabelianHyperfinite


