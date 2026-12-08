-- Prove2me | solution 1 for FrontierF135.halved_dist_det_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:28:03.105309+00:00
-- url     : https://prove2.me/submissions/b6f6815f-5fe9-49be-a13f-aa2807e7f10a

import Theorems.hex_5f.hex_5c.Thm_FrontierF135_halved_cube_order

open FrontierF135

theorem solution (d : Nat) (hd : 3 ≤ d) :
    d + 1 ≤ 2 ^ (d - 1) := by
  induction d with
  | zero => omega
  | succ k ih =>
    rcases (Nat.lt_or_ge k 3) with hlt | hge
    · have hk : k = 2 := by omega
      subst hk; decide
    · have hk1 : k + 1 - 1 = k := by omega
      have ihk : k + 1 ≤ 2 ^ (k - 1) := ih hge
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := (halved_cube_order k (by omega)).symm
      rw [hk1, hpow]
      omega
