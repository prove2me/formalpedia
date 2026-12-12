-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:59:57.096707+00:00
-- url     : https://prove2.me/submissions/c22016c8-1bef-4ea1-a59d-5771d4be4387

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (f : Nat → Int) (a b : Nat) :
    sum1ToInt f (a + b) = sum1ToInt f a + sumRangeInt (fun k => f (a + k + 1)) b := by
  unfold sum1ToInt
  induction b with
  | zero => simp [sumRangeInt]
  | succ b ih =>
    rw [← Nat.add_assoc, sumRangeInt, ih, sumRangeInt]
    have : a + b + 1 = a + (b + 1) := by omega
    rw [this]
    omega
