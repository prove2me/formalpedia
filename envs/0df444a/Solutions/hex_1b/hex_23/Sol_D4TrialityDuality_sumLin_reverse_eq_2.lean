-- Prove2me | solution 2 for D4TrialityDuality.sumLin_reverse_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:15:19.409134+00:00
-- url     : https://prove2.me/submissions/dae3a9d9-b961-4f67-8adb-e0f755f8d14c

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem solution : ∀ xs : List Nat, sumLin xs.reverse = sumLin xs
  | [] => rfl
  | x :: xs => by
    simp only [List.reverse_cons, sumLin]
    have h1 : ∀ (ys : List Nat) (v : Nat), sumLin (ys ++ [v]) = sumLin ys + v := by
      intro ys v
      induction ys with
      | nil => simp [sumLin]
      | cons y ys ih => simp only [List.cons_append, sumLin, ih]; omega
    rw [h1, solution xs]
    omega
