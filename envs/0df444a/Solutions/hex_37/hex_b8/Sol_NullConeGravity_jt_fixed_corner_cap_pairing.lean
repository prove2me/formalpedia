-- Prove2me | solution 1 for NullConeGravity.jt_fixed_corner_cap_pairing
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T03:51:16.573563+00:00
-- url     : https://prove2.me/submissions/09abcc18-b2fe-43e9-a782-40165bfff3db

import Theorems.hex_4f.hex_42.Thm_NullConeGravity_jt_fixed_matter_clock_family
import Mathlib.Analysis.InnerProductSpace.l2Space

open MeasureTheory Set Complex AddCircle
open scoped Interval ComplexConjugate InnerProductSpace

theorem solution {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (ℓ : ℝ) (hℓ : 0 < ℓ) (h : ℝ → ℂ)
    (hh : Continuous h) (compact : HasCompactSupport h)
    (normalization : (∫ u in (0 : ℝ)..ℓ, ‖h u‖ ^ 2) = 1)
    (ξ : H) (hξ : ‖ξ‖ = 1) :
    let μ : Measure ℝ := volume.restrict (Ioc 0 ℓ)
    let F := fun u => ∫ v in (0 : ℝ)..u, ‖h v‖ ^ 2
    let phase := fun (n : ℤ) (u : ℝ) => h u * fourier n (F u : AddCircle (1 : ℝ))
    ∃ ψ : ℤ → Lp H 2 μ,
      Orthonormal ℂ ψ ∧
      (∀ n, ∀ᵐ u ∂μ, ψ n u = phase n u • ξ) ∧
      (∀ n (s : Set ℝ), (∫ u in s, ‖ψ n u‖ ^ 2 ∂μ) = ∫ u in s, ‖h u‖ ^ 2 ∂μ) ∧
      (∀ m n, HasSum
        (fun j => (⟪ξ, b j⟫_ℂ * ⟪b j, ξ⟫_ℂ) *
          (∫ u in (0 : ℝ)..ℓ, conj (phase m u) * phase n u))
        (if m = n then (1 : ℂ) else 0)) ∧
      ¬ FiniteDimensional ℂ (Lp H 2 μ) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 ℓ)
  let F := fun u => ∫ v in (0 : ℝ)..u, ‖h v‖ ^ 2
  let phase := fun (n : ℤ) (u : ℝ) => h u * fourier n (F u : AddCircle (1 : ℝ))
  obtain ⟨ψ, horth, reps, prob, infinite⟩ :=
    NullConeGravity.jt_fixed_matter_clock_family ℓ hℓ h hh compact normalization ξ hξ
  change ∃ ψ : ℤ → Lp H 2 μ, _
  refine ⟨ψ, horth, reps, prob, ?_, infinite⟩
  intro m n
  have pairing : (∫ u in (0 : ℝ)..ℓ, conj (phase m u) * phase n u) =
      ⟪ψ m, ψ n⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le hℓ.le]
    apply integral_congr_ae
    filter_upwards [reps m, reps n] with u hm hn
    rw [hm, hn]
    simp [phase, F, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ, mul_comm]
  rw [pairing, orthonormal_iff_ite.mp horth m n]
  simpa [inner_self_eq_norm_sq_to_K, hξ] using
    (b.hasSum_inner_mul_inner ξ ξ).mul_right (if m = n then (1 : ℂ) else 0)
