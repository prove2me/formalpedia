-- Prove2me | solution 1 for YM135Certs.staple_hessian_and_dobrushin_certs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:11:57.952491+00:00
-- url     : https://prove2.me/submissions/9c2f394d-5fac-4665-b348-7646baea2fe2

theorem solution :
    (28 * 7 == 14 * 14) = true ∧
    (6 * 1 == 3 * 2) = true ∧
    (6 * 2 == 3 * 4) = true ∧
    (6 * 3 == 3 * 6) = true ∧
    (6 * 9 == 3 * 18) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
