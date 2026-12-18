-- Prove2me | solution 1 for QuantumEquilibria.projection_recovery
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:37:28.973527+00:00
-- url     : https://prove2.me/submissions/581ad1da-a9a8-4d9c-bcd4-f3690f47517e

import Mathlib
import Definitions.hex_ca.hex_89.Def_QuantumEquilibria_Defs

theorem solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : H →L[ℝ] H) (hP : IsStarProjection P) (v w : H) (hv : P v = v) (hw : P w = 0) :
    P (v + w) = v := by
  rw [map_add, hv, hw, add_zero]
