-- Prove2me | solution 1 for fourier_eq_integral_planeWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:55:19.063691+00:00
-- url     : https://prove2.me/submissions/0e5acf06-8f5d-4f69-9588-b9cedd5f340b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_80.hex_c3.Thm_fourierChar_eq_planeWave

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (G : ℂ → ℂ) (ξ : ℂ) :
    𝓕 G ξ = ∫ z, G z * planeWave ξ z := by
  rw [Real.fourier_eq]
  congr 1; funext z
  rw [Circle.smul_def, smul_eq_mul, fourierChar_eq_planeWave, mul_comm]
