-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.partial_sum_right_sq_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T12:00:07.07532+00:00
-- url     : https://prove2.me/submissions/e321e1e0-0a1e-4df4-ac37-8b7995b4a6a0

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (g : Nat → Int) :
    ∀ N : Nat,
      2 * sum1 (fun k => sum1 g k * g k) N = (sum1 g N) ^ 2 + sum1 (fun k => g k ^ 2) N := by
  intro N
  induction N with
  | zero => simp [sum1]
  | succ n ih =>
    simp only [sum1] at *
    grind
