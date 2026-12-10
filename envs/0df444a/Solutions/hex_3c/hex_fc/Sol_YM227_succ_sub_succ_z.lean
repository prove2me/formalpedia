-- Prove2me | solution 1 for YM227.succ_sub_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:23:17.560028+00:00
-- url     : https://prove2.me/submissions/678519e9-1e16-4e57-8acb-f0e613bdeaba

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem solution (a : Nat) : ∀ b : Nat, (a + 1) - (b + 1) = a - b
  | 0 => rfl
  | b + 1 => congrArg Nat.pred (solution a b)
