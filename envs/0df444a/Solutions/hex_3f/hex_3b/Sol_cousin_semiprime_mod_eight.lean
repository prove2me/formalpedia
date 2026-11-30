-- Prove2me | solution 1 for cousin_semiprime_mod_eight
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T16:16:49.757017+00:00
-- url     : https://prove2.me/submissions/7f17d404-cb62-40c3-ad7d-c1b4f92bc9a5

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem solution (n : ℕ) (h : IsCousinSemiprime n) : n % 8 = 5 := by
  obtain ⟨p, hp, hq, rfl⟩ := h
  have hpe : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · rw [h2] at hq
      exact absurd hq (by norm_num)
    · exact hodd
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hp8 with h1 | h3 | h5 | h7
  · have hq8 : (p + 4) % 8 = 5 := by omega
    rw [Nat.mul_mod, h1, hq8]
  · have hq8 : (p + 4) % 8 = 7 := by omega
    rw [Nat.mul_mod, h3, hq8]
  · have hq8 : (p + 4) % 8 = 1 := by omega
    rw [Nat.mul_mod, h5, hq8]
  · have hq8 : (p + 4) % 8 = 3 := by omega
    rw [Nat.mul_mod, h7, hq8]
