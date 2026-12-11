-- Prove2me | solution 2 for WindTurbineReversalV2.wSum_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:06:39.821637+00:00
-- url     : https://prove2.me/submissions/504ef650-ce2f-4e08-9e49-fddabcd8c9ef

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (w f g : Nat → Int) (n : Nat) :
    wSum w (fun i => f i - g i) n = wSum w f n - wSum w g n := by
  induction n with
  | zero => simp [wSum]
  | succ n ih => simp only [wSum, ih]; grind
