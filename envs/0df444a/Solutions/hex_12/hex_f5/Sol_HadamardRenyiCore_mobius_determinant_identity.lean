-- Prove2me | solution 1 for HadamardRenyiCore.mobius_determinant_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:53:40.006311+00:00
-- url     : https://prove2.me/submissions/e4108f42-e533-4ef5-af7f-606bc9a4380d

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s p q : Int) :
    let t := s * p - q
    (s * s) * (2 * (s * p) - q) * q * (q * q + p * p)
      - ((s * s) * (s * s) * (p * p) * (q * q) + 4 * ((s * s) * (p * p) * (q * q))
         - 4 * ((s * p) * q * (q * q)) + (q * q) * (q * q))
    = -((t * t) * ((s * s) * (q * q) - 2 * ((s * p) * q) + q * q)) := by
  intro t; simp only [t]; ring
