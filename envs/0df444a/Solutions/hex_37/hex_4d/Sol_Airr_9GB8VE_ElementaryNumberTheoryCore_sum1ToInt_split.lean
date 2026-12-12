-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_split
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:58:34.300464+00:00
-- url     : https://prove2.me/submissions/26f622df-e52a-4897-816a-b68ca16d0dc4

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.GCD.Basic
import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (f : Nat → Int) (a b : Nat) :
    sum1ToInt f (a + b) = sum1ToInt f a + sumRangeInt (fun k => f (a + k + 1)) b := by
  have step : ∀ (g : Nat → Int) (k : Nat), sumRangeInt g (k+1) = sumRangeInt g k + g k := fun _ _ => rfl
  unfold sum1ToInt
  induction b with
  | zero => simp [sumRangeInt]
  | succ b ih =>
    rw [← Nat.add_assoc, step, ih, step (fun k => f (a + k + 1)) b]
    exact Int.add_assoc _ _ _
