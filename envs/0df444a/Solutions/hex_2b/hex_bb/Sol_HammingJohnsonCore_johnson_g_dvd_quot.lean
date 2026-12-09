-- Prove2me | solution 1 for HammingJohnsonCore.johnson_g_dvd_quot
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:31:18.583154+00:00
-- url     : https://prove2.me/submissions/d8ccefac-3047-48f6-aef8-8a0f11e6e5ec

import Theorems.hex_c1.hex_f2.Thm_HammingJohnsonCore_johnson_g_sq_dvd_k_nk

open HammingJohnsonCore

theorem solution (n k : Nat) (hk : k ≤ n) :
    Nat.gcd n k ∣ (k * (n - k)) / Nat.gcd n k := by
  rcases johnson_g_sq_dvd_k_nk n k hk with ⟨m, hm⟩
  by_cases hg : Nat.gcd n k = 0
  · simp [hg]
  · have hpos : 0 < Nat.gcd n k := Nat.pos_of_ne_zero hg
    have hdiv : (k * (n - k)) / Nat.gcd n k = Nat.gcd n k * m := by
      rw [hm, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpos]
    rw [hdiv]
    exact Nat.dvd_mul_right _ _
