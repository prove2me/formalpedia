-- Prove2me | solution 1 for SchurMultiplierRicci.triangle_right_angle_roots
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:05:20.310236+00:00
-- url     : https://prove2.me/submissions/ac1e3184-f563-4419-83a2-dedb09e53691

theorem solution (u2 v2 k : Int) :
    k * k - (u2 + v2) * k + u2 * v2 = (k - u2) * (k - v2) := by
  grind
