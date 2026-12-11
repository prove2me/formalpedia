-- Prove2me | solution 1 for QuantumBiologicalClocks.T19_strong_dephasing_floor_four_thirds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:11:42.678247+00:00
-- url     : https://prove2.me/submissions/cc3e934a-e06a-4d84-8cdf-e997cbe4353d

import Mathlib.Tactic

theorem solution (p q : Int) (_hp : 0 ≤ p) (hq : 0 < q) :
    3 * (4 * (q + p)) > 4 * (q + 3 * p) := by
  first | omega | nlinarith [sq_nonneg 1] | (constructor <;> omega) | norm_num
