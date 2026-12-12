-- Prove2me | solution 2 for WoodallGCD.leadOnes_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:55:01.908863+00:00
-- url     : https://prove2.me/submissions/9324f43b-09de-4afc-a316-78be02c52865

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT
import Theorems.hex_09.hex_c6.Thm_WoodallGCD_ite_eq_left_dec
import Theorems.hex_6a.hex_8b.Thm_WoodallGCD_ite_eq_right_dec

open WoodallGCD

theorem solution (n : Nat) (y : Nat → Nat) : leadOnes n y ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold leadOnes
    cases (inferInstance : Decidable (leadOnes k y = k ∧ y k = 1)) with
    | isTrue h => rw [ite_eq_left_dec h]; omega
    | isFalse h => rw [ite_eq_right_dec h]; omega
