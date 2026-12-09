-- Prove2me | solution 1 for QuantumDivergenceSynchronization.c5_sqrt5_rational_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:46:02.001377+00:00
-- url     : https://prove2.me/submissions/3cb277fe-6d28-4797-bb56-45233245a04b

theorem solution :
    2 * 2 < 5 ∧ 5 * (2 * 2) < 5 * 5 :=
  ⟨by omega, by omega⟩
