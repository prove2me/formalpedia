-- Prove2me | solution 2 for QuantumGeneRegulation.T26_golden_ratio_peak_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:08:57.351524+00:00
-- url     : https://prove2.me/submissions/9d86ced5-0ef6-49e6-b5a0-ed97c205f4fb

theorem solution :
    ((1236 * 1236 + 2 * 1236 * 1000 - 4 * 1000000 : Int) < 0) ∧
    ((1237 * 1237 + 2 * 1237 * 1000 - 4 * 1000000 : Int) > 0) := by
  decide
