-- Prove2me | solution 1 for YM210.one_mul_p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:35:50.241601+00:00
-- url     : https://prove2.me/submissions/74f4c9cb-9346-4a23-8a8d-9ae38a7a5366

import Definitions.hex_b1.hex_07.Def_Core_88N8AJ

open YM210

theorem solution : ∀ n : Nat, 1 * n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (solution n)
