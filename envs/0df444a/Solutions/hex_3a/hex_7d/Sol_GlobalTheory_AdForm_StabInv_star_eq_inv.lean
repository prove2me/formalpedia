-- Prove2me | solution 1 for GlobalTheory.AdForm.StabInv.star_eq_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T22:16:56.256135+00:00
-- url     : https://prove2.me/submissions/a8221206-3470-4c1a-8216-8074f7fdef05

import Mathlib
set_option autoImplicit false
theorem solution {H K : Type} [Group H] [Finite H] [Field K] (φ : H →* Kˣ) (σ : K →+* ℂ) (s : H) :
    star (σ (φ s : K)) = (σ (φ s : K))⁻¹ := by
  have h1 : (σ (φ s : K)) ^ (orderOf s) = 1 := by
    have : (φ s) ^ (orderOf s) = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
    have h2 : ((φ s : Kˣ) : K) ^ (orderOf s) = 1 := by have := congrArg Units.val this; simpa using this
    rw [← map_pow, h2, map_one]
  have hpos : 0 < orderOf s := orderOf_pos s
  have hn : ‖σ (φ s : K)‖ = 1 := by
    have := norm_pow (σ (φ s : K)) (orderOf s)
    rw [h1, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp this.symm
  rw [Complex.inv_def]
  have : Complex.normSq (σ (φ s : K)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hn]; norm_num
  rw [this]; simp [Complex.star_def]
