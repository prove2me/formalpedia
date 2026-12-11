-- Prove2me | solution 1 for SchmidtHolonomyMatching.T30_dc5_exact_sign_flip
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:39:24.660252+00:00
-- url     : https://prove2.me/submissions/e9a28191-3c02-46d9-9389-f918a419943d

theorem solution :
    (2 * 2 * 2 - 7 * (2 * 2) + 11 * 2 - 4 : Int) = -2 ∧
    (3 * 3 * 3 - 7 * (3 * 3) + 11 * 3 - 4 : Int) = -7 ∧
    (4 * 4 * 4 - 7 * (4 * 4) + 11 * 4 - 4 : Int) = -8 ∧
    (5 * 5 * 5 - 7 * (5 * 5) + 11 * 5 - 4 : Int) = 1 := by
  decide
