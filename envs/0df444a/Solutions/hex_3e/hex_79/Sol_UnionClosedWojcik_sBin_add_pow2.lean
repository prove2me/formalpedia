-- Prove2me | solution 1 for UnionClosedWojcik.sBin_add_pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:08:55.870434+00:00
-- url     : https://prove2.me/submissions/466d3b25-3530-4139-951b-672e870c5223

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik
import Theorems.hex_92.hex_8f.Thm_UnionClosedWojcik_popcount_add_pow2

open UnionClosedWojcik in
theorem solution (t k : Nat) (hk : k ≤ 2 ^ t) :
    sBin (2 ^ t + k) = sBin (2 ^ t) + k + sBin k := by
  induction k with
  | zero => simp [sBin]
  | succ m ih =>
    have hm : m < 2 ^ t := by omega
    have h1 : 2 ^ t + (m + 1) = (2 ^ t + m) + 1 := by omega
    rw [h1, sBin, ih (by omega), popcount_add_pow2 t m hm, sBin]
    omega
