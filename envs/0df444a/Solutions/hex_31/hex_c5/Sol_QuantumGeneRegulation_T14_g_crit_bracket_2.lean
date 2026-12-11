-- Prove2me | solution 2 for QuantumGeneRegulation.T14_g_crit_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:05:57.755858+00:00
-- url     : https://prove2.me/submissions/2c58555e-11d1-407d-854c-03c5f17f3083

theorem solution :
    ((2095 * 2095 - 1000000 : Int) > 3389000) ∧ ((2096 * 2096 - 1000000 : Int) < 3394000) := by
  decide
