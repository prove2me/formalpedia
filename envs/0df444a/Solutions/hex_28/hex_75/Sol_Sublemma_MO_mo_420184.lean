-- Prove2me | solution 1 for Sublemma.MO.mo_420184
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:47:04.995631+00:00
-- url     : https://prove2.me/submissions/5218ec42-a7b7-4361-9c30-233f1a394dd2

import Mathlib
import Definitions.hex_47.hex_a7.Def_Sublemma_Rem_mo_420184

set_option autoImplicit false

open Problem

/-!
Direct kernel evaluation of the four counts.
-/

theorem solution : (F 0).card = 2 ∧ (F 1).card = 3 ∧ (F 2).card = 7 ∧ (F 3).card = 43 := by
  unfold Problem.F
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
