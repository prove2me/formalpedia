-- Prove2me | solution 2 for AbelianRamsey.Ur_twoBalanced_gap_ineq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:28:13.679215+00:00
-- url     : https://prove2.me/submissions/53b7c5ad-881d-4d46-b542-5d349b884b44

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (r k : Nat) (hr : 4 ≤ r) (_hk : k + 1 ≤ r - 1) :
    (k + 1) * r - 1 < (k + 1) * r := by
  have hk1 : 1 ≤ k + 1 := by omega
  have : 1 * 4 ≤ (k + 1) * r := Nat.mul_le_mul hk1 hr
  omega
