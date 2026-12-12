-- Prove2me | solution 2 for YM247.torus_minimal_area
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:23:13.939639+00:00
-- url     : https://prove2.me/submissions/e50e68c0-d50b-4761-ae29-395c3dbd6e43

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem solution (L R T : Nat) (hR : 2 * R ≤ L) (hT : 2 * T ≤ L) :
    2 * (R * T) ≤ L * L := by
  have h1 : (2 * R) * (2 * T) ≤ L * L := by
    have a1 : (2 * R) * (2 * T) ≤ L * (2 * T) := Nat.mul_le_mul_right (2 * T) hR
    have a2 : L * (2 * T) ≤ L * L := Nat.mul_le_mul_left L hT
    omega
  have h2 : (2 * R) * (2 * T) = 4 * (R * T) := by
    rw [Nat.mul_assoc 2 R (2 * T), ← Nat.mul_assoc R 2 T, Nat.mul_comm R 2,
        Nat.mul_assoc 2 R T, ← Nat.mul_assoc 2 2 (R * T)]
  omega
