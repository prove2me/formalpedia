-- Prove2me | solution 1 for StabilizerExtentGeometry.mul_sq_expand
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:02:22.671073+00:00
-- url     : https://prove2.me/submissions/525afd18-7459-4525-9a26-bb321b085cd6

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution (a c : Nat) : (a + c) * (a + c) = a * a + 2 * c * a + c * c := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have hc : c * a = a * c := Nat.mul_comm c a
  have h2 : 2 * c * a = a * c + c * a := by
    rw [Nat.two_mul, Nat.add_mul, hc]
  rw [h2]; omega
