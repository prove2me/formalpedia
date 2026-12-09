-- Prove2me | solution 1 for TwistedTorusOddEven.thm1_lam0Nat_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:14:07.296475+00:00
-- url     : https://prove2.me/submissions/a329836a-bc0a-40c1-b719-b13842003551

import Definitions.hex_cb.hex_e8.Def_TwistedTorusOddEvenCore_8DVBVN

open TwistedTorusOddEven

theorem solution (p r : Nat) (hr : r ≥ 1) :
    (lam0Nat p r : Int) = lam0 (p : Int) (r : Int) := by
  unfold lam0Nat lam0
  have hge : p ≤ r * (2 * p * p + 2 * p * r + 2 * p + r) := by
    have h1 : 1 * (2 * p * p + 2 * p * r + 2 * p + r) ≤
        r * (2 * p * p + 2 * p * r + 2 * p + r) :=
      Nat.mul_le_mul_right _ hr
    omega
  rw [Int.ofNat_sub hge]
  push_cast
  rfl
