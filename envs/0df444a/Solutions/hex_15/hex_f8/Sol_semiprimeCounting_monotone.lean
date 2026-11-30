-- Prove2me | solution 1 for semiprimeCounting_monotone
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T16:17:49.283261+00:00
-- url     : https://prove2.me/submissions/cb294fc1-cb4f-4eac-a168-a84a6d881a7f

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem solution : Monotone semiprimeCounting := by
  intro m n hmn
  simp only [semiprimeCounting]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
  exact ⟨Nat.lt_of_lt_of_le hx.1 (Nat.succ_le_succ hmn), hx.2⟩
