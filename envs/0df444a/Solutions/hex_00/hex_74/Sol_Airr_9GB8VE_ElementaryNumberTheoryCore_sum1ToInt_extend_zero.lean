-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_extend_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:57:34.743832+00:00
-- url     : https://prove2.me/submissions/7610e2b2-ac0f-435e-86dc-c6f35a3578bb

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.GCD.Basic
import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {f : Nat → Int} {a b : Nat} (hab : a ≤ b)
    (hzero : ∀ k, a < k → k ≤ b → f k = 0) :
    sum1ToInt f b = sum1ToInt f a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction c with
  | zero => rfl
  | succ c ih =>
    have h1 := ih (Nat.le_add_right _ _) (fun k h1 h2 => hzero k h1 (by omega))
    have : sum1ToInt f (a + (c+1)) = sum1ToInt f (a + c) + f (a + c + 1) := by
      show sumRangeInt _ (a + c + 1) = sumRangeInt _ (a + c) + _
      rfl
    rw [this, h1, hzero (a+c+1) (by omega) (by omega)]; simp
