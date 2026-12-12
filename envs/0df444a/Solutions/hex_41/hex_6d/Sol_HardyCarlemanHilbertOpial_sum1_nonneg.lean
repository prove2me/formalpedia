-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.sum1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:41:01.810328+00:00
-- url     : https://prove2.me/submissions/b2203525-0c3c-4b37-96e3-22c97849c76f

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution {f : Nat → Int} (hf : ∀ k, 1 ≤ k → 0 ≤ f k) :
    ∀ n : Nat, 0 ≤ sum1 f n := by
  intro n
  induction n with
  | zero => simp [sum1]
  | succ n ih =>
    have h2 := hf (n+1) (by omega)
    simp only [sum1]
    omega
