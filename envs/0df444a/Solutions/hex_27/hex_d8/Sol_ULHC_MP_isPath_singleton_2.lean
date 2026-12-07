-- Prove2me | solution 2 for ULHC.MP.isPath_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:44:45.961586+00:00
-- url     : https://prove2.me/submissions/a2f276c5-e7b8-491e-8e47-63d9bfd057c6

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable {src mid tgt : α → Bool} {edge : α → α → Bool} {w : α → ℕ}
theorem solution {x : α} :
    IsPath src mid tgt edge [x] ↔ src x = true ∧ tgt x = true := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
