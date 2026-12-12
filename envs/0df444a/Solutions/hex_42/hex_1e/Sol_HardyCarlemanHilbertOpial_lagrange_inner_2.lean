-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.lagrange_inner
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T12:00:05.513537+00:00
-- url     : https://prove2.me/submissions/e8940f6d-64fc-4217-8c66-6923b50cfee3

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (g : Nat → Int) (c : Int) :
    ∀ n : Nat,
      sum1 (fun i => (g i - c) ^ 2) n
        = sum1 (fun i => g i ^ 2) n - 2 * c * sum1 g n + (n : Int) * c ^ 2 := by
  intro n
  induction n with
  | zero => simp [sum1]
  | succ n ih =>
    simp only [sum1, ih]; push_cast
    grind
