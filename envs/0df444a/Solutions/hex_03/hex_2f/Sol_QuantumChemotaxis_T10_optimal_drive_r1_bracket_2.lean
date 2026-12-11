-- Prove2me | solution 2 for QuantumChemotaxis.T10_optimal_drive_r1_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:00:40.6893+00:00
-- url     : https://prove2.me/submissions/276f0639-ee80-4339-bd7a-28afe3c9d258

theorem solution :
    ((605 * 605 + 6 * 605 * 1000 - 4 * 1000 * 1000 : Int) < 0) ∧
    ((606 * 606 + 6 * 606 * 1000 - 4 * 1000 * 1000 : Int) > 0) := by
  decide
