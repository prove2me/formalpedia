-- Prove2me | solution 1 for value_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:12:29.814137+00:00
-- url     : https://prove2.me/submissions/ab94087e-0302-404a-a3f0-fbe6c818f6e0

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a0.hex_98.Thm_polar_mem_ball
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_8f.hex_a5.Thm_hasDerivAt_polar_angle
public import Theorems.hex_64.hex_71.Thm_continuous_fderiv_polar_comp
public import Theorems.hex_41.hex_8a.Thm_cf_tail_le
public import Theorems.hex_09.hex_7a.Thm_summable_norm_cf
public import Theorems.hex_69.hex_b5.Thm_exp_two_pi_mul_I_eq
public import Theorems.hex_f5.hex_9b.Thm_polar_mem_closedBall

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (ball 0 R)) {R2 M : ℝ} (hR2 : R2 < R)
    (hM : ∀ z ∈ closedBall (0 : ℂ) R2, ‖fderiv ℝ ψ z‖ ≤ M) {ρ : ℝ} (hρ : ρ ∈ Ioc 0 R2)
    (N : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun m => ‖angCoeff ψ m ρ‖) ∧
      ∑' m : ℤ, (if N < m.natAbs then ‖angCoeff ψ m ρ‖ else 0) ≤
        t * (R2 * M) ^ 2 / 2 +
          (∑' m : ℤ, if N < m.natAbs then 1 / (m : ℝ) ^ 2 else 0) / (2 * t) := by
  have habs : |ρ| < R := by rw [abs_of_pos hρ.1]; linarith [hρ.2]
  have dF : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => ψ (ρ * cexp (θ * I)))
      (fderiv ℝ ψ (ρ * cexp (θ * I)) (ρ * cexp (θ * I) * I)) θ := fun θ =>
    (hψ.hasFDerivAt (polar_mem_ball θ habs)).comp_hasDerivAt θ (hasDerivAt_polar_angle ρ θ)
  have cF' : Continuous fun θ : ℝ => fderiv ℝ ψ (ρ * cexp (θ * I)) (ρ * cexp (θ * I) * I) :=
    (continuous_fderiv_polar_comp hψ habs).clm_apply (by fun_prop)
  have hper : (fun θ : ℝ => ψ (ρ * cexp (θ * I))) (2 * π) =
      (fun θ : ℝ => ψ (ρ * cexp (θ * I))) 0 := by
    simp only; rw [exp_two_pi_mul_I_eq]
  have hB : ∀ θ : ℝ, ‖fderiv ℝ ψ (ρ * cexp (θ * I)) (ρ * cexp (θ * I) * I)‖ ≤ R2 * M := by
    intro θ
    refine ((fderiv ℝ ψ _).le_opNorm _).trans ?_
    have hn : ‖(ρ : ℂ) * cexp (θ * I) * I‖ = ρ := by
      simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ.1]
    rw [hn]
    have h1 := hM _ (polar_mem_closedBall hρ θ)
    have h2 := norm_nonneg (fderiv ℝ ψ ((ρ : ℂ) * cexp (θ * I)))
    nlinarith [hρ.1, hρ.2]
  exact ⟨summable_norm_cf dF cF' hper hB, (cf_tail_le dF cF' hper hB N ht).2⟩
