-- Prove2me | solution 1 for WalshScramble.sumInt_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:34:33.986484+00:00
-- url     : https://prove2.me/submissions/c5b3fb92-cbb6-4b6f-92d2-e21e685eefeb

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution (m : Nat) (c : Int) (f : Nat → Int) :
    sumInt m (fun i => c * f i) = c * sumInt m f := by
  induction m with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih, Int.mul_add]
