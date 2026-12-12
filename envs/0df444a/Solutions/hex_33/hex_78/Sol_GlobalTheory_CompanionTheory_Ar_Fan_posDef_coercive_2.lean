-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Fan.posDef_coercive
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:30:49.046958+00:00
-- url     : https://prove2.me/submissions/a29c50e4-9cc7-409c-af4c-8a1d191716f0

import Mathlib
open Matrix
theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin n → ℝ, ε * ‖x‖ ^ 2 ≤ x ⬝ᵥ (A *ᵥ x) := by
  have hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x) := by
    intro x hx
    have := hA.dotProduct_mulVec_pos (x := x) hx
    simpa using this
  set f : (Fin n → ℝ) → ℝ := fun x => x ⬝ᵥ (A *ᵥ x) with hf
  have hcont : Continuous f := by
    simp only [hf, dotProduct, mulVec]
    fun_prop
  set S : Set (Fin n → ℝ) := Metric.sphere 0 1 with hS
  have hSc : IsCompact S := isCompact_sphere _ _
  by_cases hne : S.Nonempty
  · obtain ⟨y, hy, hmin⟩ := hSc.exists_isMinOn hne hcont.continuousOn
    have hy0 : y ≠ 0 := by
      intro h; rw [h] at hy; simp [hS] at hy
    refine ⟨f y, hpos y hy0, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp [hf]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hu : ‖(‖x‖⁻¹) • x‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
      have hmem : (‖x‖⁻¹) • x ∈ S := by simp [hS, hu]
      have h1 := hmin hmem
      simp only [Set.mem_ofPred_eq] at h1
      have h2 : f x = ‖x‖ ^ 2 * f ((‖x‖⁻¹) • x) := by
        simp only [hf, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        field_simp
      show _ ≤ f x
      rw [h2]
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖x‖)
      linarith
  · refine ⟨1, one_pos, fun x => ?_⟩
    have : x = 0 := by
      by_contra h
      apply hne
      refine ⟨(‖x‖⁻¹) • x, ?_⟩
      have hxn : 0 < ‖x‖ := norm_pos_iff.2 h
      simp [hS, norm_smul, inv_mul_cancel₀ hxn.ne']
    subst this; simp
