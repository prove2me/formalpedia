-- Prove2me | solution 3 for HardyCarlemanHilbertOpial.lagrange_inner
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:15:13.086831+00:00
-- url     : https://prove2.me/submissions/5055f07e-6b88-44b9-8d43-7a9b469dd5bd

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (g : Nat → Int) (c : Int) :
    ∀ n : Nat,
      sum1 (fun i => (g i - c) ^ 2) n
        = sum1 (fun i => g i ^ 2) n - 2 * c * sum1 g n + (n : Int) * c ^ 2
  | 0 => by simp [sum1]
  | m + 1 => by
    simp only [sum1, solution g c m]
    have hcast : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
    rw [hcast]; grind
