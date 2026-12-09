-- Prove2me | solution 1 for YM210.succ_add_p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:34:32.277817+00:00
-- url     : https://prove2.me/submissions/d53d0b7a-6d64-4e0f-baeb-22837c63ab03

import Definitions.hex_b1.hex_07.Def_Core_88N8AJ

open YM210

theorem solution (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (solution a b)
