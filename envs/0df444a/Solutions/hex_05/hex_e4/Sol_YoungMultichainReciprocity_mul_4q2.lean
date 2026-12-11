-- Prove2me | solution 1 for YoungMultichainReciprocity.mul_4q2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:48:23.733196+00:00
-- url     : https://prove2.me/submissions/6f08f0bf-117f-4a3b-9853-626f3c5c8b28

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity

theorem solution (q : Nat) : (2 * q) * (2 * q) = 4 * (q * q) := by
  calc
    (2 * q) * (2 * q) = 2 * (q * (2 * q)) := Nat.mul_assoc _ _ _
    _ = 2 * ((2 * q) * q) := by rw [Nat.mul_comm q (2 * q)]
    _ = 2 * (2 * (q * q)) := by rw [Nat.mul_assoc 2 q q]
    _ = (2 * 2) * (q * q) := (Nat.mul_assoc 2 2 (q * q)).symm
    _ = 4 * (q * q) := rfl
