-- Prove2me | solution 1 for D4TrialityDuality.sumPrefixSqAcc_append
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:15:02.659408+00:00
-- url     : https://prove2.me/submissions/d069b3d4-244b-4440-a8e7-21fe583107e3

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem solution (acc : Nat) :
    ∀ (xs : List Nat) (v : Nat),
      sumPrefixSqAcc acc (xs ++ [v]) =
      sumPrefixSqAcc acc xs + (acc + sumLin xs + v) * (acc + sumLin xs + v)
  | [], v => by simp [sumPrefixSqAcc, sumLin]
  | x :: xs, v => by
    simp only [List.cons_append, sumPrefixSqAcc, sumLin]
    rw [solution (acc + x) xs v]
    have e : acc + (x + sumLin xs) + v = acc + x + sumLin xs + v := by omega
    rw [e]
    omega
