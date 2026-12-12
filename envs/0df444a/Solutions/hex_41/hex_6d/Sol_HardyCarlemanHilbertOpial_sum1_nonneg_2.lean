-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.sum1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T11:21:33.460479+00:00
-- url     : https://prove2.me/submissions/801f9afa-1cac-42ad-b054-04477a8ea676

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution {f : Nat → Int} (hf : ∀ k, 1 ≤ k → 0 ≤ f k) :
    ∀ n : Nat, 0 ≤ sum1 f n
  | 0 => by simp [sum1]
  | n + 1 => by
    simp only [sum1]
    have h1 := solution hf n
    have h2 := hf (n + 1) (by omega)
    omega
