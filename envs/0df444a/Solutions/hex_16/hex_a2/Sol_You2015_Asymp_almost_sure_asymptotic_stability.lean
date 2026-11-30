-- Prove2me | solution 1 for You2015.Asymp.almost_sure_asymptotic_stability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:21:55.074421+00:00
-- url     : https://prove2.me/submissions/6731ed8b-e446-4467-a477-e1a43705d95a

import Theorems.hex_99.hex_27.Thm_You2015_Asymp_as_conv_of_h_infinity
import Theorems.hex_3f.hex_ef.Thm_You2015_Asymp_h_infinity_stability

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open You2015.Asymp

theorem solution
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ)
    (Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (hU : C21 U Ut Ux Uxx) (lam₁ lam₂ : ℝ) (h31 : Assumption31 Γ f u g U Ut Ux Uxx lam₁ lam₂)
    (τ : ℝ≥0) (h35 : Condition35 K₁ K₂ K₃ lam₁ lam₂ τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => x t ω) atTop (𝓝 0) :=
  as_conv_of_h_infinity Γ f u g K₁ K₂ K₃ h21 h22 τ h35.1 h35.2.2 x₀ r₀ P S x hx
    (h_infinity_stability Γ hΓ f u g K₁ K₂ K₃ h21 h22 U Ut Ux Uxx hU lam₁ lam₂ h31 τ h35
      x₀ r₀ P S x hx)
