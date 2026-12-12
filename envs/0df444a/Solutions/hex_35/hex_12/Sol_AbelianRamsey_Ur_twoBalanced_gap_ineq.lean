-- Prove2me | solution 1 for AbelianRamsey.Ur_twoBalanced_gap_ineq
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:21:27.470384+00:00
-- url     : https://prove2.me/submissions/69420598-0c0e-4280-8ae0-c272f636dc31

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (r k : Nat) (hr : 4 ≤ r) (_hk : k + 1 ≤ r - 1) :
    (k + 1) * r - 1 < (k + 1) * r := by
  have h : 0 < (k + 1) * r := Nat.mul_pos (Nat.succ_pos k) (by omega)
  omega
