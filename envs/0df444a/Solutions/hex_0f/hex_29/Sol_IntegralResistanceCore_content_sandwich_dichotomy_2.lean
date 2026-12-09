-- Prove2me | solution 2 for IntegralResistanceCore.content_sandwich_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:12:21.010315+00:00
-- url     : https://prove2.me/submissions/bb4ff3d9-ac8b-45dc-8bf6-464951900216

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem solution (c s1 : Nat) (hc : 0 < c)
    (h1 : c ∣ s1) (h2 : s1 ∣ 2 * c) :
    s1 = c ∨ s1 = 2 * c := by
  rcases h1 with ⟨k, rfl⟩
  rcases h2 with ⟨m, hm⟩
  have hkm : k * m = 2 := by
    have hEq : c * (k * m) = c * 2 := by
      calc
        c * (k * m) = (c * k) * m := by rw [Nat.mul_assoc]
        _ = 2 * c := hm.symm
        _ = c * 2 := Nat.mul_comm 2 c
    exact Nat.eq_of_mul_eq_mul_left hc hEq
  have hk_pos : 0 < k := by
    by_cases hk0 : k = 0
    · subst hk0; simp at hkm
    · omega
  have hk_le : k ≤ 2 := by
    have hm_pos : 1 ≤ m := by
      by_cases hm0 : m = 0
      · subst hm0; simp at hkm
      · omega
    have hle : k * 1 ≤ k * m := Nat.mul_le_mul_left k hm_pos
    omega
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · left; exact Nat.mul_one c
  · right; exact Nat.mul_comm c 2
