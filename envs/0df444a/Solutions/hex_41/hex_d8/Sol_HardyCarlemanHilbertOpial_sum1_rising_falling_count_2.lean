-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.sum1_rising_falling_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:43:17.836967+00:00
-- url     : https://prove2.me/submissions/86c12dde-7137-46ad-99cb-1255165d5afc

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (y : Nat → Int) :
    ∀ M : Nat, sum1 (isRising y) M + sum1 (isFalling y) M = (M : Int)
  | 0 => by simp [sum1]
  | m + 1 => by
    have ih := solution y m
    simp only [sum1, isRising, isFalling]
    have hcast : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
    rw [hcast]; split <;> split <;> omega
