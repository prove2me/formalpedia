-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.pos_neg_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:40:36.027405+00:00
-- url     : https://prove2.me/submissions/f11ffa9e-ab5b-419c-a83d-0dde5e458ad8

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (y : Nat → Int) (hy0 : y 0 = 0) :
    ∀ k : Nat, y k = sum1 (posInc y) k - sum1 (negInc y) k
  | 0 => by simp [sum1, hy0]
  | n + 1 => by
    have ih := solution y hy0 n
    simp only [sum1, posInc, negInc]
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub]
    split <;> split <;> omega
