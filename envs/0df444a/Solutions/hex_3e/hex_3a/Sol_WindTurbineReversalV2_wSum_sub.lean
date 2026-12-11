-- Prove2me | solution 1 for WindTurbineReversalV2.wSum_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:06:39.757414+00:00
-- url     : https://prove2.me/submissions/80bab235-99ad-4e71-9ad7-36b40b1abc32

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (w f g : Nat → Int) (n : Nat) :
    wSum w (fun i => f i - g i) n = wSum w f n - wSum w g n := by
  induction n with
  | zero => simp [wSum]
  | succ n ih => simp only [wSum, ih]; rw [Int.mul_sub]; omega
