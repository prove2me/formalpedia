-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.binom_symm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:40:27.572283+00:00
-- url     : https://prove2.me/submissions/3bd6078f-d501-48fc-94aa-7a78d2402082

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G
import Theorems.hex_80.hex_6c.Thm_Airr_9SJV2G_CliffordOddLocaliser_binom_gt
import Theorems.hex_66.hex_e1.Thm_Airr_9SJV2G_CliffordOddLocaliser_binom_self

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution (n k : Nat) (hk : k ≤ n) : binom n (n - k) = binom n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero => simp [binom, binom_self]
    | succ k' =>
      by_cases hlt : k' + 1 = n + 1
      · have : k' = n := by omega
        subst this
        simp only [Nat.sub_self, binom, binom_self, binom_gt k' (k' + 1) (by omega), Nat.add_zero]
      · have hk' : k' ≤ n := by omega
        have hk1 : k' + 1 ≤ n := by omega
        have hsub : n + 1 - (k' + 1) = (n - (k' + 1)) + 1 := by omega
        rw [hsub]
        simp only [binom]
        have heq2 : n - (k' + 1) + 1 = n - k' := by omega
        rw [heq2, ih (k' + 1) hk1, ih k' hk']
        omega
