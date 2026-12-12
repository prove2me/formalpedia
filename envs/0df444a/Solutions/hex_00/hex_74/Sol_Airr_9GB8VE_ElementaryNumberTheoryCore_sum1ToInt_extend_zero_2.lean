-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_extend_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:00:13.753269+00:00
-- url     : https://prove2.me/submissions/0390b3a5-837b-41a7-8a83-f80b1020d6e3

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_37.hex_4d.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_split
import Theorems.hex_91.hex_ac.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sumRangeInt_congr
import Theorems.hex_64.hex_ff.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sumRangeInt_zero

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {f : Nat → Int} {a b : Nat} (hab : a ≤ b)
    (hzero : ∀ k, a < k → k ≤ b → f k = 0) :
    sum1ToInt f b = sum1ToInt f a := by
  have heq : a + (b - a) = b := by omega
  have hsp := sum1ToInt_split f a (b - a)
  rw [heq] at hsp
  rw [hsp]
  have hz : sumRangeInt (fun k => f (a + k + 1)) (b - a) = 0 := by
    have hcongr : sumRangeInt (fun k => f (a + k + 1)) (b - a) = sumRangeInt (fun _ => 0) (b - a) := by
      apply sumRangeInt_congr
      intro k hk
      exact hzero (a + k + 1) (by omega) (by omega)
    rw [hcongr, sumRangeInt_zero]
  rw [hz, Int.add_zero]
