-- Prove2me | solution 1 for YmBhanotCreutz.succ_add_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:42:24.708803+00:00
-- url     : https://prove2.me/submissions/0b185264-a73b-414a-bbb5-199c7bec84e7

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC

open YmBhanotCreutz

theorem solution (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
