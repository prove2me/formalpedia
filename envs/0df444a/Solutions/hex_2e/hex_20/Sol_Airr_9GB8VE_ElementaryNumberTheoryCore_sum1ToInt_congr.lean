-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:54:51.534719+00:00
-- url     : https://prove2.me/submissions/b88f0d6c-d361-4dc4-b0d7-c47684c41abd

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_91.hex_ac.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sumRangeInt_congr

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {f g : Nat → Int} {n : Nat} (h : ∀ k, 1 ≤ k → k ≤ n → f k = g k) :
    sum1ToInt f n = sum1ToInt g n := by
  apply sumRangeInt_congr
  intro k hk
  exact h (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hk
