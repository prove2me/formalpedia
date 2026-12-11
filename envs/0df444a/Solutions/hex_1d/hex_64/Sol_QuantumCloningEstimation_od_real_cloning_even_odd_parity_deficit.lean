-- Prove2me | solution 1 for QuantumCloningEstimation.od_real_cloning_even_odd_parity_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:13:57.632058+00:00
-- url     : https://prove2.me/submissions/6fae5c1b-69cf-4883-8a12-c8c9a04b0ca2

theorem solution (d M : Int) (hd : 2 ≤ d) :
    (2 * M + d) * (2 * M + d) - ((2 * M + d - 2) * (2 * M + d - 2) + 8 * M) = 4 * (d - 1) ∧
    0 < 4 * (d - 1) := by
  exact ⟨by grind, by omega⟩
