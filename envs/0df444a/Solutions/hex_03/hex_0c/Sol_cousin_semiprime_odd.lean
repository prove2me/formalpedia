-- Prove2me | solution 1 for cousin_semiprime_odd
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T16:16:53.431895+00:00
-- url     : https://prove2.me/submissions/26bd0476-f79d-49b6-8c22-668ff00a3bad

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem solution (n : ℕ) (h : IsCousinSemiprime n) : Odd n := by
  obtain ⟨p, hp, hq, rfl⟩ := h
  have hpe : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · rw [h2] at hq
      exact absurd hq (by norm_num)
    · exact hodd
  exact Odd.mul (Nat.odd_iff.mpr hpe) (Nat.odd_iff.mpr (by omega))
