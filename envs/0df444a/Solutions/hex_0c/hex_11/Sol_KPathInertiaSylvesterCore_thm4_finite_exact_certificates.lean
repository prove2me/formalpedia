-- Prove2me | solution 1 for KPathInertiaSylvesterCore.thm4_finite_exact_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:24:20.833607+00:00
-- url     : https://prove2.me/submissions/43c9c2ed-3f88-4870-afaa-f46deb5deada

theorem solution :
    -- Exact det(T_{k+2}) = 7 - k and det(B_{k+2}) = k - 8 at boundary k = 7, 8, 9:
    ((7 : Int) - 7 = 0 ∧ (7 : Int) - 8 = -1 ∧ (7 : Int) - 9 = -2 ∧
     (7 : Int) - 8 = -1 ∧ (8 : Int) - 8 = 0 ∧ (9 : Int) - 8 = 1) ∧
    -- Exact periodic negative-inertia increments for k = 2..10:
    (2 * 0 / 4 = 0 ∧ 2 * 2 / 2 = 2 ∧ 4 * 2 / 4 = 2 ∧ 4 * 4 / 2 = 8 ∧
     6 * 4 / 4 = 6 ∧ 6 * 6 / 2 = 18 ∧ 8 * 6 / 4 = 12 ∧ 8 * 8 / 2 = 32 ∧ 10 * 8 / 4 = 20) := by
  decide
