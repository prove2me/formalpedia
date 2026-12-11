-- Prove2me | solution 2 for QuantumBiologicalClocks.T19_strong_dephasing_floor_four_thirds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:17:03.501108+00:00
-- url     : https://prove2.me/submissions/58ccaf05-979d-4d6c-83f0-b26d4c1b285e

theorem solution (p q : Int) (_hp : 0 ≤ p) (hq : 0 < q) :
    3 * (4 * (q + p)) > 4 * (q + 3 * p) := by
  omega
