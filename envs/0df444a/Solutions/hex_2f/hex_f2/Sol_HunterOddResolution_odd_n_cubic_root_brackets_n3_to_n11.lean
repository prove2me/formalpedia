-- Prove2me | solution 1 for HunterOddResolution.odd_n_cubic_root_brackets_n3_to_n11
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:53:12.474461+00:00
-- url     : https://prove2.me/submissions/1476e370-4734-4349-9e16-b73d1a38d498

theorem solution :
    let P (r p q : Int) : Int :=
      r * (r + 1) * p^3 + 3 * (r + 1) * p^2 * q + 6 * r * p * q^2 - 6 * q^3
    P 1 58740 100000 < 0 ∧ P 1 58741 100000 > 0 ∧
    P 2 37113 100000 < 0 ∧ P 2 37114 100000 > 0 ∧
    P 3 27106 100000 < 0 ∧ P 3 27107 100000 > 0 ∧
    P 4 21342 100000 < 0 ∧ P 4 21343 100000 > 0 ∧
    P 5 17597 100000 < 0 ∧ P 5 17598 100000 > 0 := by
  decide
