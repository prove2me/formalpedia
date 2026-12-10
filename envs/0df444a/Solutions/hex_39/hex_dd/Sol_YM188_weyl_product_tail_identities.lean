-- Prove2me | solution 1 for YM188.weyl_product_tail_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:11:51.500333+00:00
-- url     : https://prove2.me/submissions/9cc4e787-a16a-4153-a7ca-ead5ecd90304

import Mathlib.Tactic.Ring

theorem solution (d p : Nat) :
    (d * d * ((d + p) + 2 * p) + 3 * p * p * (d + p) = (d + p) * (d + p) * (d + p) + 2 * p * p * p) ∧
    (d * d + 2 * p * (d + p) = (d + p) * (d + p) + p * p) := by
  constructor <;> ring
