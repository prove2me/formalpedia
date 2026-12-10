-- Prove2me | solution 1 for Airr_9ZN8EY.d4_hessian_lipschitz_cleared_radical_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:37:17.723678+00:00
-- url     : https://prove2.me/submissions/000ee853-41bc-4a66-a9fc-97ffdf0c6faf

theorem solution :
    -- Compare raw D4: 8 * (15 + 2*sqrt(33)) = 120 + 16*sqrt(33)
    -- against raw Z4: 6 * (28 + 8*sqrt(5)) = 168 + 48*sqrt(5)
    -- Strict rational upper/lower bridges: 16*sqrt(33) < 92 (since 256*33 = 8448 < 8464 = 92^2)
    -- and 48*sqrt(5) > 107 (since 2304*5 = 11520 > 11449 = 107^2),
    -- so 8*C0(3) < 120 + 92 = 212 < 275 = 168 + 107 < 6*C0(4)!
    (256 * 33 < 92 * 92) ∧ (107 * 107 < 2304 * 5) ∧ (120 + 92 < 168 + 107) := by
  decide
