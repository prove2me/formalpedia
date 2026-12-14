-- Prove2me | solution 1 for DRORSEquiv.subgradient_minimizes_g
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:34:25.883863+00:00
-- url     : https://prove2.me/submissions/6c5b0d84-106c-4f00-af1e-5a131b7f191e

import Mathlib
import Definitions.hex_85.hex_08.Def_DRORSEquiv_rsValue
import Definitions.hex_f0.hex_0e.Def_DRORSEquiv_subdiff

open DRORSEquiv

theorem solution {E Ω : Type*} {S : ℕ} (M : Model E Ω S)
    (τrs α : ℝ) (hα : α ∈ subdiff (rsValue M) τrs) (hneg : α < 0) (τ : ℝ) :
    (τrs : EReal) + ((-1 / α : ℝ) : EReal) * (rsValue M τrs : EReal) ≤
      (τ : EReal) + ((-1 / α : ℝ) : EReal) * (rsValue M τ : EReal) := by
  have hθ : 0 < -1 / α := div_pos_of_neg_of_neg (by norm_num) hneg
  calc
    _ = (τ : EReal) + ((-1 / α : ℝ) : EReal) *
        ((rsValue M τrs : EReal) + ((α * (τ - τrs) : ℝ) : EReal)) := by
      rw [← EReal.coe_ennreal_toReal hα.1.ne]
      simp only [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
      rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hneg.ne]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hα.2 τ) (EReal.coe_nonneg.mpr hθ.le))
