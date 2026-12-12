-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.sum1_abs_inc_split
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:48:28.216718+00:00
-- url     : https://prove2.me/submissions/ccf058c6-0d33-4217-ab3e-9184b8d944c7

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (y : Nat → Int) :
    ∀ M : Nat,
      sum1 (fun k => (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) M
        = sum1 (fun k => (y (k - 1) + y k) * posInc y k) M
          + sum1 (fun k => (y (k - 1) + y k) * negInc y k) M := by
  intro M
  induction M with
  | zero => simp [sum1]
  | succ n ih =>
    simp only [sum1, ih]
    have : ((y (n+1) - y (n + 1 - 1)).natAbs : Int) = posInc y (n+1) + negInc y (n+1) := by
      unfold posInc negInc
      split_ifs <;> omega
    rw [this]; ring
