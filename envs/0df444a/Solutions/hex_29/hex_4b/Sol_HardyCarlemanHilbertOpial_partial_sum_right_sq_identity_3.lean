-- Prove2me | solution 3 for HardyCarlemanHilbertOpial.partial_sum_right_sq_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:36:22.152879+00:00
-- url     : https://prove2.me/submissions/3365a95d-3da6-4e80-bf47-9560e2ef03f0

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (g : Nat → Int) :
    ∀ N : Nat,
      2 * sum1 (fun k => sum1 g k * g k) N = (sum1 g N) ^ 2 + sum1 (fun k => g k ^ 2) N
  | 0 => by simp [sum1]
  | n + 1 => by
    have ih := solution g n
    simp only [sum1]
    grind
