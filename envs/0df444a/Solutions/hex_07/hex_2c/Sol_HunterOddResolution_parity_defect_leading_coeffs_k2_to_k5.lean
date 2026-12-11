-- Prove2me | solution 1 for HunterOddResolution.parity_defect_leading_coeffs_k2_to_k5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:52:55.719287+00:00
-- url     : https://prove2.me/submissions/a7b79bb6-7367-49b9-b6a4-f6ade32fb738

theorem solution :
    20 * 2 * 1 = 40 ∧
    20 * 3 * 2 = 3 * 40 ∧
    20 * 4 * 3 = 3 * 80 ∧
    20 * 5 * 4 = 400 := by
  decide
