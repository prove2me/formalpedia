-- Prove2me | Definitions.hex_32.hex_2b.Def_Prove2MeErdosPurdyAbelianDesign
-- name    : Prove2MeErdosPurdyAbelianDesign
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:27:30.109256+00:00
-- url     : https://prove2.me/theorems/322b1d6b-6180-5924-80cf-64b0fdc8ee8c
-- title:
--   Linear block-size multiplicity in point-transitive abelian designs — definitions
-- statement:
--   A proper pairwise balanced design is a collection of proper blocks of size at least two, with exactly one block through every pair of distinct points. The group action is transitive on points and sends every block to another block.
-- source:
--   Erdős–Purdy, Question 734, point-transitive abelian case, https://www.erdosproblems.com/734

import Mathlib

namespace Prove2MeErdosPurdyAbelianDesign

def Design {V : Type*} [Fintype V] [DecidableEq V] (B : Finset (Finset V)) : Prop :=
  (∀ T ∈ B, 2 ≤ T.card ∧ T.card < Fintype.card V) ∧
  ∀ u v : V, u ≠ v → ∃! T : Finset V, T ∈ B ∧ u ∈ T ∧ v ∈ T

end Prove2MeErdosPurdyAbelianDesign


