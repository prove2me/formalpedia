-- Prove2me | solution 1 for D4TrialityDuality.sumLin_reverse_eq
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:15:01.291504+00:00
-- url     : https://prove2.me/submissions/adf690f7-48df-43c8-af24-659669900c39

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

open D4TrialityDuality

theorem solution : ∀ xs : List Nat, sumLin xs.reverse = sumLin xs := by
  have append (xs : List Nat) (x : Nat) : sumLin (xs ++ [x]) = sumLin xs + x := by
    induction xs with
    | nil => simp [sumLin]
    | cons y ys ih => simp [sumLin, ih, Nat.add_assoc]
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.reverse_cons, append, ih, sumLin, Nat.add_comm]
