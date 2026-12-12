-- Prove2me | solution 2 for OV82.binom_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:39:54.903757+00:00
-- url     : https://prove2.me/submissions/7b3f5928-f877-4ded-9bd3-fe48062c4a62

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_d0.hex_10.Thm_OV82_binom_gt_zero

open OV82

theorem solution (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [binom, ih, binom_gt_zero n (n + 1) (by omega)]
