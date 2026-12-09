-- Prove2me | solution 1 for YM199.mul_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:22:00.488591+00:00
-- url     : https://prove2.me/submissions/1b78ea98-bae3-4d40-a72b-0d78a5fad410

import Theorems.hex_86.hex_bc.Thm_YM199_add_assoc_z

open YM199

theorem solution (a b : Nat) : (c : Nat) -> a * (b + c) = a * b + a * c
  | 0 => rfl
  | Nat.succ c => Eq.trans (congrArg (fun x => x + a) (solution a b c)) (add_assoc_z (a * b) (a * c) a)
