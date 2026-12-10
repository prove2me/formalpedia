-- Prove2me | solution 1 for YM182.peter_weyl_u2_power_sum_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:30:18.820257+00:00
-- url     : https://prove2.me/submissions/dbe204ae-0990-4ff9-92bf-497d7e416581

theorem solution :
    (3 * 3 = 1 + 3 + 5) ∧
    (3 * 3 * 3 * 3 = 3 * 1 + 6 * 3 + 6 * 5 + 3 * 7 + 1 * 9) ∧
    (1 + 1 + 1 = 3) ∧
    (3 + 6 + 6 + 3 + 1 = 19) := by
  refine ⟨by decide, by decide, by decide, by decide⟩
