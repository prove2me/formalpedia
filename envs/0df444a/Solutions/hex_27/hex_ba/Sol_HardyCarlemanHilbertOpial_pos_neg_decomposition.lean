-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.pos_neg_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:47:23.649047+00:00
-- url     : https://prove2.me/submissions/b2abc4c7-362f-4a30-9b26-7acf650f17db

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (y : Nat → Int) (hy0 : y 0 = 0) :
    ∀ k : Nat, y k = sum1 (posInc y) k - sum1 (negInc y) k := by
  intro k
  induction k with
  | zero => simp [sum1, hy0]
  | succ n ih =>
    simp only [sum1]
    have : y (n+1) = y n + (posInc y (n+1) - negInc y (n+1)) := by
      unfold posInc negInc
      simp only [Nat.add_sub_cancel]
      split_ifs <;> omega
    linarith
