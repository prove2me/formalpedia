-- Prove2me | solution 2 for HadamardRenyiCore.landau_pollak_bernstein_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:27:07.710954+00:00
-- url     : https://prove2.me/submissions/260c45c8-ca31-4a30-837e-fc3fa2ae7c71

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s k d : Int) :
    let v := d - k
    let a0 := 4 * (s * s * s) + 20 * (s * s) + 16 * s - 8
    let a1 := -6 * (s * s * s) - 18 * (s * s) - 8 * s + 16
    let a2 := 4 * (s * s * s) + 4 * (s * s) - 8
    let a3 := -(s * s * s) + s * s
    3 * (a0 * (d * d * d) + a1 * (k * d * d) + a2 * (k * k * d) + a3 * (k * k * k)) =
      bernB0 s * (v * v * v)
      + 3 * bernB1 s * (k * v * v)
      + 3 * bernB2 s * (k * k * v)
      + bernB3 s * (k * k * k) := by
  intro v a0 a1 a2 a3
  simp only [v, a0, a1, a2, a3, bernB0, bernB1, bernB2, bernB3]
  ring
