-- Prove2me | solution 1 for cousin_semiprime_totient
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T21:57:49.122254+00:00
-- url     : https://prove2.me/submissions/ce8a05ad-9d30-4d95-a43d-64565847d2b6

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_ab.hex_12.Thm_gap_semiprime_totient

theorem solution (n : ℕ) (h : IsCousinSemiprime n) :
    ∃ p, p.Prime ∧ (p + 4).Prime ∧ n = p * (p + 4) ∧
      n.totient = (p - 1) * (p + 3) := by
  obtain ⟨p, hp, hq, rfl, htot⟩ :=
    gap_semiprime_totient 4 n (by norm_num) ((gap_semiprime_four_iff n).mp h)
  refine ⟨p, hp, hq, rfl, ?_⟩
  rw [htot]
  have h : p + 4 - 1 = p + 3 := by omega
  rw [h]
