-- Prove2me | solution 1 for YM199.mul_assoc_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:22:17.055725+00:00
-- url     : https://prove2.me/submissions/a7e6a001-82e7-435d-990a-4589402a1967

import Theorems.hex_15.hex_4c.Thm_YM199_mul_add_z

open YM199

theorem solution (a b : Nat) : (c : Nat) -> (a * b) * c = a * (b * c)
  | 0 => rfl
  | Nat.succ c => Eq.trans (congrArg (fun x => x + a * b) (solution a b c)) (Eq.symm (mul_add_z a (b * c) b))
