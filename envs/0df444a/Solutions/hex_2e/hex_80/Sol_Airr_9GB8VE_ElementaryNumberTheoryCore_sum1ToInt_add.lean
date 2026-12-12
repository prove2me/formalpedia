-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:55:19.563791+00:00
-- url     : https://prove2.me/submissions/6175954f-b76f-43e2-8a3d-187b115fa71d

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_89.hex_d9.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sumRangeInt_add

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (f g : Nat → Int) (n : Nat) :
    sum1ToInt (fun k => f k + g k) n = sum1ToInt f n + sum1ToInt g n :=
  sumRangeInt_add (fun k => f (k + 1)) (fun k => g (k + 1)) n
