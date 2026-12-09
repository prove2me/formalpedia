-- Prove2me | solution 2 for CriticalSparseQ2.lemma_2_2_clique_threshold_ge6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:06:40.336725+00:00
-- url     : https://prove2.me/submissions/8dccfea4-4483-40ee-bcb6-dda00d31dac4

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution (n s : Nat) (hn : 6 ≤ n)
    (hedge : s * (s - 1) ≤ 2 * (n - 2)) : 2 * s ≤ n := by
  by_cases hs : s ≤ 3
  · omega
  · have hs4 : 4 ≤ s := by omega
    -- For s ≥ 4, s * (s - 1) ≥ 4 * s - 4 = 2 * (2 * s - 2)!
    have hmul : 4 * (s - 1) ≤ s * (s - 1) := Nat.mul_le_mul_right (s - 1) hs4
    omega
