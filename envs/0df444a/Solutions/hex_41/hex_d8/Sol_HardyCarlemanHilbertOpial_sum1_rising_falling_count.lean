-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.sum1_rising_falling_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:48:06.761711+00:00
-- url     : https://prove2.me/submissions/ecacb27e-8810-468e-a6a2-4282899da196

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (y : Nat → Int) :
    ∀ M : Nat, sum1 (isRising y) M + sum1 (isFalling y) M = (M : Int) := by
  intro M
  induction M with
  | zero => simp [sum1]
  | succ n ih =>
    simp only [sum1]
    have : isRising y (n+1) + isFalling y (n+1) = 1 := by
      unfold isRising isFalling
      split_ifs <;> omega
    push_cast
    linarith
