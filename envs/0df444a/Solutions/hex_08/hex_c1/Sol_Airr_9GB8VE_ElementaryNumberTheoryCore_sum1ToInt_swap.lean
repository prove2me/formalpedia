-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:56:04.383966+00:00
-- url     : https://prove2.me/submissions/8ef090b8-48a3-4302-a138-a8411a76d20a

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_d1.hex_33.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sumRangeInt_swap

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (f : Nat → Nat → Int) (m n : Nat) :
    sum1ToInt (fun i => sum1ToInt (fun j => f i j) n) m =
    sum1ToInt (fun j => sum1ToInt (fun i => f i j) m) n :=
  sumRangeInt_swap (fun i j => f (i + 1) (j + 1)) m n
