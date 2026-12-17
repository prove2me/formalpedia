-- Prove2me | solution 1 for GlobalTheory.exists_common_denominator
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T04:39:45.419585+00:00
-- url     : https://prove2.me/submissions/ee0b4d5b-ad5a-40d3-b997-0a159554e722

import Mathlib

open NumberField

theorem solution (E : Type) [Field E] [NumberField E] (n : ℕ) (f : Fin n → E) :
    ∃ d : ℕ, 0 < d ∧ ∀ j, IsIntegral ℤ ((d : E) * f j) := by
  classical
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image f)
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy0, fun j => ?_⟩
  have hj := hy (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j))
  rw [zsmul_eq_mul] at hj
  have e : ((y.natAbs : ℕ) : E) * f j = algebraMap ℤ E y.sign * ((y : E) * f j) := by
    rw [eq_intCast, ← mul_assoc, ← Int.cast_mul, Int.sign_mul_self, Int.cast_natCast]
  rw [e]; exact isIntegral_algebraMap.mul hj
