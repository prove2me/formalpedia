-- Prove2me | solution 1 for WoodallGCD.leadOnes_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:49:27.755054+00:00
-- url     : https://prove2.me/submissions/0a15c8f7-51b6-487c-ba07-8ee804207810

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem le_aux (n : Nat) (y : Nat → Nat) : leadOnes n y ≤ n := by
  induction n with
  | zero => simp [leadOnes]
  | succ k ih =>
    simp only [leadOnes]
    by_cases h : leadOnes k y = k ∧ y k = 1
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega

theorem solution (n : Nat) (y : Nat → Nat) : leadOnes n y ≤ n := le_aux n y
