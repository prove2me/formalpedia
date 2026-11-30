-- Prove2me | solution 1 for cousin_semiprime_primeFactorsList
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T21:57:45.967438+00:00
-- url     : https://prove2.me/submissions/3791ae9e-e243-4d67-ba33-619de1e10bf6

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_b1.hex_c5.Thm_gap_semiprime_primeFactorsList

theorem solution (n : ℕ) (h : IsCousinSemiprime n) :
    ∃ p, p.Prime ∧ (p + 4).Prime ∧ n = p * (p + 4) ∧
      n.primeFactorsList = [p, p + 4] :=
  gap_semiprime_primeFactorsList 4 n (by norm_num) ((gap_semiprime_four_iff n).mp h)
