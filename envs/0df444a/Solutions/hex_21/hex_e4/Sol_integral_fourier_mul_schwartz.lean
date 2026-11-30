-- Prove2me | solution 1 for integral_fourier_mul_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:46:15.599786+00:00
-- url     : https://prove2.me/submissions/b1a87945-4e45-46ae-8b10-709f3ac6b71a

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {K : ℂ → ℂ} (hK : Integrable K) (ψ : 𝓢(ℂ, ℂ)) :
    ∫ ξ, 𝓕 K ξ * ψ ξ = ∫ x, K x * 𝓕 (ψ : ℂ → ℂ) x := by
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ))
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℂ)
      Real.continuous_fourierChar continuous_inner hK ψ.integrable
  simpa [VectorFourier.fourierIntegral, Real.fourier_eq,
    ContinuousLinearMap.mul, LinearMap.flip_apply, real_inner_comm] using h
