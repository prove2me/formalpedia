-- Prove2me | solution 1 for Airr_9Q3TDC.thm1_sub260_allN_breakthrough
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:57:27.602741+00:00
-- url     : https://prove2.me/submissions/f86ec579-faef-43e4-93e5-b41c47c61f40

import Theorems.hex_1e.hex_70.Thm_Airr_9Q3TDC_lt_of_add_succ_z

open Airr_9Q3TDC

theorem solution :
    2591 < 2600 ∧ 2685 < 2700 ∧ 2790 < 2800 ∧
    2827 < 2871 ∧ 2790 < 2842 ∧ 2685 < 2765 ∧ 2591 < 2688 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_add_succ_z (k := 8) rfl
  · exact lt_of_add_succ_z (k := 14) rfl
  · exact lt_of_add_succ_z (k := 9) rfl
  · exact lt_of_add_succ_z (k := 43) rfl
  · exact lt_of_add_succ_z (k := 51) rfl
  · exact lt_of_add_succ_z (k := 79) rfl
  · exact lt_of_add_succ_z (k := 96) rfl
