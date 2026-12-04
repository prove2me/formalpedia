-- Prove2me | solution 1 for LefebvreLemmas.nt_prime_dvd_pow_sub_pow_sq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:48:01.874492+00:00
-- url     : https://prove2.me/submissions/732786f7-94c6-407c-b9b7-359359406693

import Mathlib

set_option autoImplicit false
theorem solution (p : ℕ) (hp : p.Prime) (a b : ℤ) (h : (p : ℤ) ∣ a ^ p - b ^ p) :
    (p : ℤ) ^ 2 ∣ a ^ p - b ^ p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  push_cast at hz
  simp only [ZMod.pow_card] at hz
  have hd : (p : ℤ) ∣ a - b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa only [Int.cast_sub] using hz)
  simpa using dvd_sub_pow_of_dvd_sub hd 1
