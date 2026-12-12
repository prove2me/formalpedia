-- Prove2me | solution 1 for D4TrialityDuality.sumPrefixSq_eq_rev
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:15:52.994242+00:00
-- url     : https://prove2.me/submissions/042f1da0-9c83-4087-8c84-879ee192fd78

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N
import Theorems.hex_1b.hex_23.Thm_D4TrialityDuality_sumLin_reverse_eq
import Theorems.hex_25.hex_04.Thm_D4TrialityDuality_sumPrefixSqAcc_append

set_option maxRecDepth 200000
open D4TrialityDuality

theorem solution : ∀ rs : List Nat, sumPrefixSq rs.reverse = sumPrefixSqRev rs
  | [] => rfl
  | v :: xs => by
    unfold sumPrefixSq
    simp only [List.reverse_cons, sumPrefixSqRev]
    rw [sumPrefixSqAcc_append 0 xs.reverse v, sumLin_reverse_eq xs]
    have ih := solution xs
    unfold sumPrefixSq at ih
    rw [ih]
    have e : (0 + sumLin xs + v) = (v + sumLin xs) := by omega
    rw [e]
    omega
