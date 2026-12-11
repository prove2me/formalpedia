-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.binom_gt_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:01:03.853657+00:00
-- url     : https://prove2.me/submissions/db9f1440-a6c7-4fa3-ab31-eeb314d0691b

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution : ∀ n k : Nat, n < k → binom n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ j =>
      unfold binom
      rw [ih j (by omega), ih (j + 1) (by omega)]
