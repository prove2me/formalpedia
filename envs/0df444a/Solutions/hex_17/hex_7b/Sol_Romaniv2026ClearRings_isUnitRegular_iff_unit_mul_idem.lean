-- Prove2me | solution 1 for Romaniv2026ClearRings.isUnitRegular_iff_unit_mul_idem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:31:32.56013+00:00
-- url     : https://prove2.me/submissions/dcaabdea-e678-4dc0-b3cb-dd9ed9fd9ce3

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib
open Romaniv2026ClearRings

open Matrix

theorem solution {R : Type} [Ring R] (r : R) :
    IsUnitRegular r ↔ ∃ f w : R, IsIdempotentElem f ∧ IsUnit w ∧ r = w * f := by
  constructor
  · rintro ⟨v, ⟨u, rfl⟩, h⟩
    refine ⟨(u : R) * r, ((u⁻¹ : Rˣ) : R), ?_, Units.isUnit _, ?_⟩
    · show (u : R) * r * ((u : R) * r) = (u : R) * r
      calc (u : R) * r * ((u : R) * r) = (u : R) * (r * (u : R) * r) := by noncomm_ring
        _ = (u : R) * r := by rw [h]
    · rw [← mul_assoc, Units.inv_mul, one_mul]
  · rintro ⟨f, w, hf, ⟨u, rfl⟩, rfl⟩
    refine ⟨((u⁻¹ : Rˣ) : R), Units.isUnit _, ?_⟩
    calc (u : R) * f * ((u⁻¹ : Rˣ) : R) * ((u : R) * f) = (u : R) * f * (((u⁻¹ : Rˣ) : R) * (u : R)) * f := by noncomm_ring
      _ = (u : R) * f := by rw [Units.inv_mul, mul_one, mul_assoc, hf.eq]


