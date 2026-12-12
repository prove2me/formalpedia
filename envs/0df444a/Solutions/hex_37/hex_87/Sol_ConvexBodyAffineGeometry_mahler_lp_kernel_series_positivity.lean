-- Prove2me | solution 1 for ConvexBodyAffineGeometry.mahler_lp_kernel_series_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:45:42.609217+00:00
-- url     : https://prove2.me/submissions/3fe318c5-7a7a-420d-8255-def44c37e79a

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution :
    ∀ (d k : Nat), 2 ≤ d → 2 ≤ k → d < d ^ k
  | _, 0, _, hk => by omega
  | _, 1, _, hk => by omega
  | d, 2, hd, _ => by
    have hpow : d ^ 2 = d * d := by grind
    rw [hpow]
    have h2 : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
    omega
  | d, k + 3, hd, _ => by
    have ih := solution d (k + 2) hd (by omega)
    have hstep : d ^ (k + 3) = d ^ (k + 2) * d := Nat.pow_succ d (k + 2)
    rw [hstep]
    have hmul : d ^ (k + 2) * 2 ≤ d ^ (k + 2) * d := Nat.mul_le_mul_left (d ^ (k + 2)) hd
    omega
