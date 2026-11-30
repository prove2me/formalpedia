-- Prove2me | solution 1 for Leopoldt.defect_eq_zero_cyclotomicField
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-09-27T02:18:29.351238+00:00
-- url     : https://prove2.me/submissions/a11387b2-fd56-44b9-aa55-d36109d247cc

import Definitions.hex_ac.hex_4a.Def_LeopoldtDefect
import Theorems.hex_02.hex_54.Thm_Leopoldt_defect_le_units_rank_sub_one
import Theorems.hex_ba.hex_6a.Thm_Leopoldt_units_rank_cyclotomicField
import Theorems.hex_f7.hex_9d.Thm_Leopoldt_defect_eq_zero_cyclotomicField_of_four_lt_totient

open NumberField

theorem solution (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Leopoldt.defect p (CyclotomicField n ℚ) = 0 := by
  by_cases h : 4 < n.totient
  · exact Leopoldt.defect_eq_zero_cyclotomicField_of_four_lt_totient p n h
  · have h1 := Leopoldt.defect_le_units_rank_sub_one p (CyclotomicField n ℚ)
    have h2 := Leopoldt.units_rank_cyclotomicField n
    have h3 : n.totient / 2 - 1 ≤ 1 := by omega
    omega
