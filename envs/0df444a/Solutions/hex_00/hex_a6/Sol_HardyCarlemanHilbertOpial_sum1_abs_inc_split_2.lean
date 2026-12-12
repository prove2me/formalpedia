-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.sum1_abs_inc_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:43:29.217861+00:00
-- url     : https://prove2.me/submissions/74b5b455-e895-489e-923e-54a4378eef2a

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (y : Nat → Int) :
    ∀ M : Nat,
      sum1 (fun k => (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) M
        = sum1 (fun k => (y (k - 1) + y k) * posInc y k) M
          + sum1 (fun k => (y (k - 1) + y k) * negInc y k) M
  | 0 => by simp [sum1]
  | m + 1 => by
    have ih := solution y m
    rw [sum1, sum1, sum1]
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    have hstep : (y m + y (m + 1)) * ((y (m + 1) - y m).natAbs : Int)
        = (y m + y (m + 1)) * posInc y (m + 1) + (y m + y (m + 1)) * negInc y (m + 1) := by
      unfold posInc negInc; rw [hsub]
      by_cases h : y m ≤ y (m + 1)
      · have hnot : ¬ (y (m + 1) < y m) := by omega
        have habs : ((y (m + 1) - y m).natAbs : Int) = y (m + 1) - y m := by omega
        simp only [h, hnot, ↓reduceIte, habs]; grind
      · have hlt : y (m + 1) < y m := by omega
        have habs : ((y (m + 1) - y m).natAbs : Int) = y m - y (m + 1) := by omega
        simp only [h, hlt, ↓reduceIte, habs]; grind
    omega
