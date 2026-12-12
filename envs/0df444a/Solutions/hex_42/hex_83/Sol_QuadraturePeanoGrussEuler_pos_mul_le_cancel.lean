-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.pos_mul_le_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:20:32.069357+00:00
-- url     : https://prove2.me/submissions/30acbbee-23d6-4430-a334-bb927a977f3a

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem solution (c a b : Int) (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hpos : 0 < c * (a - b) := Int.mul_pos hc (by omega)
    have hexp : c * (a - b) = c * a - c * b := by grind
    omega
