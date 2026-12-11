-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm12_bochner_qudit_ceiling_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:39:47.185278+00:00
-- url     : https://prove2.me/submissions/d073b066-fd15-4022-a797-f0715ceb3eea

theorem solution :
    (3 * (3 - 1) = (6 : Int)) /\ (6 < 3 * 3 - 2) /\
    (4 * (4 - 1) = (12 : Int)) /\ (12 < 4 * 4 - 2) /\
    (5 * (5 - 1) = (20 : Int)) /\ (20 < 5 * 5 - 2) := by
  decide
