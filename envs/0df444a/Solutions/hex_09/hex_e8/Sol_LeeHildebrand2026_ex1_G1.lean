-- Prove2me | solution 1 for LeeHildebrand2026.ex1_G1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:24:24.087107+00:00
-- url     : https://prove2.me/submissions/0db8d1d4-3a24-4992-b5b5-92fe8c810409

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib
open LeeHildebrand2026

open Finset

theorem solution : ∀ i : Fin 4, ex1B i 1 < ex1B i 2 ∨ ex1B i 1 < ex1B i 3 := by
  intro i; fin_cases i <;> simp [ex1B] <;> norm_num


