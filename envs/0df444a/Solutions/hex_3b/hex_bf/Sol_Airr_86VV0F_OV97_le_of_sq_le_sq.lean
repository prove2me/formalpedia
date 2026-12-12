-- Prove2me | solution 1 for Airr_86VV0F.OV97.le_of_sq_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:37:33.421213+00:00
-- url     : https://prove2.me/submissions/c205f36f-80e2-42f0-868e-b7f114e74049

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (hsq : x * x ≤ y * y) : x ≤ y := by
  rcases Int.le_total x y with h | h
  · exact h
  · have hlt : x = y ∨ y < x := by omega
    rcases hlt with rfl | hgt
    · exact Int.le_refl x
    · have h1 : y * y ≤ x * y := Int.mul_le_mul_of_nonneg_right h hy
      have h2 : x * y < x * x := by
        have hmul : 0 < x * (x - y) := Int.mul_pos (by omega) (by omega)
        rw [Int.mul_sub] at hmul; omega
      omega
