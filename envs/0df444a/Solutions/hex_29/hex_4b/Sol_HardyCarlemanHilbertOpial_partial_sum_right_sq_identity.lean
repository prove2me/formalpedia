-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.partial_sum_right_sq_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:52:24.846713+00:00
-- url     : https://prove2.me/submissions/7383f50f-0a8f-4258-85cc-1686d50780a1

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H
open HardyCarlemanHilbertOpial

theorem solution (g : Nat → Int) :
    ∀ N : Nat,
      2 * sum1 (fun k => sum1 g k * g k) N = (sum1 g N) ^ 2 + sum1 (fun k => g k ^ 2) N := by
  intro N; induction N with
  | zero => simp [sum1]
  | succ n ih =>
    simp only [sum1] at *
    nlinarith [ih]
