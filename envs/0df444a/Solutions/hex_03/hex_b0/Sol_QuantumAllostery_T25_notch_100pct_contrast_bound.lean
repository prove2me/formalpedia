-- Prove2me | solution 1 for QuantumAllostery.T25_notch_100pct_contrast_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:15:37.76954+00:00
-- url     : https://prove2.me/submissions/3351a992-4ade-4398-aee8-f4c199f7edea


theorem solution (R al s : Int)
    (hR : 0 < R) (hal : 0 < al) (hs : 0 < s) (hsq : al * (s * s) = R) :
    al * (s * s) + al * s + R = 2 * R + al * s ∧
    R * (al * s) < 2 * (al * (s * s)) + (1 + 2 * al + R * al) * s + (1 + 2 * R) := by
  have h1 := Int.mul_pos hal hs
  have h2 : 0 < R * (al * s) := Int.mul_pos hR h1
  constructor
  · omega
  · grind
