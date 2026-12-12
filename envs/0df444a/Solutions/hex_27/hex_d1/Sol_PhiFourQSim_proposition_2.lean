-- Prove2me | solution 1 for PhiFourQSim.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T16:53:30.440376+00:00
-- url     : https://prove2.me/submissions/28b42a83-82dd-4e27-9eb4-5d8e82937723

import Mathlib

theorem solution {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (M : K →ₗ.[ℂ] K) (hM : M.IsFormalAdjoint M)
    (ψ : M.domain) (hMψ : M ψ ∈ M.domain) (hψ : ‖(ψ : K)‖ = 1) :
    ‖inner ℂ (ψ : K) (M ψ)‖ ≤ Real.sqrt (RCLike.re (inner ℂ (ψ : K) (M ⟨M ψ, hMψ⟩))) := by
  have h : inner ℂ (ψ : K) (M ⟨M ψ, hMψ⟩) = inner ℂ (M ψ) (M ψ) := by
    have := hM ψ ⟨M ψ, hMψ⟩
    simpa using this.symm
  rw [h]
  have h2 : RCLike.re (inner ℂ (M ψ) (M ψ)) = ‖M ψ‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h2, Real.sqrt_sq (norm_nonneg _)]
  calc ‖inner ℂ (ψ : K) (M ψ)‖ ≤ ‖(ψ : K)‖ * ‖M ψ‖ := norm_inner_le_norm _ _
    _ = _ := by rw [hψ, one_mul]
