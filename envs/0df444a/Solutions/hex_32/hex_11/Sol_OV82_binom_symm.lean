-- Prove2me | solution 1 for OV82.binom_symm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:40:27.778635+00:00
-- url     : https://prove2.me/submissions/5f1baaf1-ad81-4c49-9d4b-51fc0df3d43a

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_31.hex_ea.Thm_OV82_binom_self

open OV82

theorem solution (n k : Nat) (h : k ≤ n) : binom n (n - k) = binom n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp [binom, binom_self]
    | succ k' =>
      by_cases hkn : k' = n
      · have h0 : n + 1 - (k' + 1) = 0 := by omega
        rw [h0, hkn, binom_self]; rfl
      · have hsub : n + 1 - (k' + 1) = (n - (k' + 1)) + 1 := by omega
        have hsub2 : n - (k' + 1) + 1 = n - k' := by omega
        rw [hsub]
        change binom n (n - (k' + 1)) + binom n (n - (k' + 1) + 1) = binom n k' + binom n (k' + 1)
        rw [hsub2, ih (k' + 1) (by omega), ih k' (by omega)]
        exact Nat.add_comm _ _
