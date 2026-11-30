-- Prove2me | solution 1 for cousin_semiprime_isSemiprime
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T21:57:42.627509+00:00
-- url     : https://prove2.me/submissions/529f8889-c733-4112-9411-e1c885576ea5

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_a9.hex_1b.Thm_gap_semiprime_semiprime

theorem solution (n : ℕ) (h : IsCousinSemiprime n) :
    Nat.IsSemiprime n :=
  gap_semiprime_semiprime 4 n ((gap_semiprime_four_iff n).mp h)
