-- Prove2me | solution 1 for GlobalTheory.GalLift.Assembly.exists_ev
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T04:46:52.485977+00:00
-- url     : https://prove2.me/submissions/8c409166-2976-4075-92c3-9240f98d936b

import Mathlib

open MeasureTheory IsDedekindDomain NumberField
open scoped TensorProduct InnerProductSpace
noncomputable section
variable {L : Type} [Field L] {G : Type} [Group G] [Fintype G] {C Y H : Type} [AddCommGroup Y] [Module L Y]
  [AddCommGroup H] [Module ℂ H]
variable {P : Type} [AddCommGroup P] [Module ℂ P]

theorem solution (ev : H →ₗ[ℂ] P) {κ : ℂ} (hκ : ‖κ‖ = 1) {n : ℕ} (a : Fin n → ℂ) (t : Fin n → H) (θ : P)
    (hθ : κ • θ = ∑ k, a k • ev (t k)) : ∃ s, ev s = θ := by
  have hκ0 : κ ≠ 0 := by intro h0; rw [h0, norm_zero] at hκ; exact zero_ne_one hκ
  refine ⟨κ⁻¹ • ∑ k, a k • t k, ?_⟩
  rw [map_smul, map_sum]; simp only [map_smul]
  rw [← hθ, smul_smul, inv_mul_cancel₀ hκ0, one_smul]

