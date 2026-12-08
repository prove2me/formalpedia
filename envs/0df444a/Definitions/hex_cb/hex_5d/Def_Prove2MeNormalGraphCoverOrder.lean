-- Prove2me | Definitions.hex_cb.hex_5d.Def_Prove2MeNormalGraphCoverOrder
-- name    : Prove2MeNormalGraphCoverOrder
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:38:32.09261+00:00
-- url     : https://prove2.me/theorems/cb5dcaf2-acba-5ab0-99be-e0fba69d4e9a
-- title:
--   Gajser–Mohar’s optimal polynomial degree for normal graph covers — definitions
-- statement:
--   Both families cover every vertex, with the respective size bounds, and every clique meets every stable set. The lower-bound base uses natural quotient, implementing the floor.
-- source:
--   Gajser and Mohar, Minimal Normal Graph Covers, concluding question in §4, https://arxiv.org/pdf/1601.01129#page=15

import Mathlib

namespace Prove2MeNormalGraphCoverOrder

def HasNormalCover {n : ℕ} (c s : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ C S : Finset (Finset (Fin n)),
    (∀ x : Fin n, (∃ A ∈ C, x ∈ A) ∧ ∃ B ∈ S, x ∈ B) ∧
    (∀ A ∈ C, A.card ≤ c ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) ∧
    (∀ B ∈ S, B.card ≤ s ∧ ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) ∧
    ∀ A ∈ C, ∀ B ∈ S, ∃ x, x ∈ A ∧ x ∈ B

def growth (c b : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 c, b^i

end Prove2MeNormalGraphCoverOrder


