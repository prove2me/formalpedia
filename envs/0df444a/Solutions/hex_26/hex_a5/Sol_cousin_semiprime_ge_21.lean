-- Prove2me | solution 1 for cousin_semiprime_ge_21
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T21:57:22.269719+00:00
-- url     : https://prove2.me/submissions/23e0970e-3749-4cf6-924f-b86d1a31dc3f

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_86.hex_24.Thm_gap_semiprime_ge_even

theorem solution (n : ℕ) (h : IsCousinSemiprime n) : 21 ≤ n :=
  gap_semiprime_ge_even 4 n (by norm_num) (by norm_num) ((gap_semiprime_four_iff n).mp h)
