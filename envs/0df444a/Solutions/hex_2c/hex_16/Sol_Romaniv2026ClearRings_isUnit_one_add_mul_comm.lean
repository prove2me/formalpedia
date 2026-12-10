-- Prove2me | solution 1 for Romaniv2026ClearRings.isUnit_one_add_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:55:08.648527+00:00
-- url     : https://prove2.me/submissions/a1811a86-ae9d-4200-9abd-23fbf1b0b9fd

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib
open Romaniv2026ClearRings
open Matrix

theorem aux {R : Type} [Ring R] (a b : R) (h : IsUnit (1 + a * b)) : IsUnit (1 + b * a) := by
  obtain ⟨v, hv1, hv2⟩ := isUnit_iff_exists.mp h
  refine isUnit_iff_exists.mpr ⟨1 - b * v * a, ?_, ?_⟩
  · have : (1 + b * a) * (1 - b * v * a) = 1 + b * a - b * ((1 + a * b) * v) * a := by noncomm_ring
    rw [this, hv1]; noncomm_ring
  · have : (1 - b * v * a) * (1 + b * a) = 1 + b * a - b * (v * (1 + a * b)) * a := by noncomm_ring
    rw [this, hv2]; noncomm_ring

theorem solution {R : Type} [Ring R] (a b : R) :
    IsUnit (1 + a * b) ↔ IsUnit (1 + b * a) := ⟨aux a b, aux b a⟩
