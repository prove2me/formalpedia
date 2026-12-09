-- Prove2me | solution 1 for IntegralResistanceCore.content_sandwich_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:12:19.34871+00:00
-- url     : https://prove2.me/submissions/b7241308-95f2-4547-af53-b8d34e0320ac

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore
theorem solution (c s1 : Nat) (hc : 0 < c)
    (h1 : c ∣ s1) (h2 : s1 ∣ 2 * c) :
    s1 = c ∨ s1 = 2 * c := by
  obtain ⟨k, rfl⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have hkj : k * j = 2 := Nat.eq_of_mul_eq_mul_left hc (by rw [← Nat.mul_assoc, ← hj, Nat.mul_comm])
  have hk : k ≤ 2 := Nat.le_of_dvd (by decide) ⟨j, hkj.symm⟩
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, Nat.zero_mul] at hkj
    exact absurd hkj (by decide)
  rcases (by omega : k = 1 ∨ k = 2) with h | h
  · left; rw [h, Nat.mul_one]
  · right; rw [h, Nat.mul_comm]
