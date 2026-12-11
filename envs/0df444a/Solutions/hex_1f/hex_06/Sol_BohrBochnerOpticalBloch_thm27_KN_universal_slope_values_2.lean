-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm27_KN_universal_slope_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:43:24.347519+00:00
-- url     : https://prove2.me/submissions/c8e99d0a-1edc-4732-b9e1-328b77fee310

theorem solution :
    let num (N : Int) := N * N + 2
    let den (N : Int) := 2 * N * N * (N + 1)
    (num 2 * 4 = den 2 * 1) /\
    (num 3 * 72 = den 3 * 11) /\
    (num 4 * 80 = den 4 * 9) /\
    (num 5 * 100 = den 5 * 9) := by
  decide
