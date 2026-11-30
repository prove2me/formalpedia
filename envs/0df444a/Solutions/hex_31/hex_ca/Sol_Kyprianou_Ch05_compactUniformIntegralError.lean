-- Prove2me | solution 1 for Kyprianou.Ch05.compactUniformIntegralError
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:59:27.87896+00:00
-- url     : https://prove2.me/submissions/50584ce9-22f2-4521-b714-fc15dcf2143a

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem solution
    (μ : Measure Real) [IsFiniteMeasure μ]
    (hs : ∀ᵐ z ∂μ, z ∈ Icc (0 : Real) 1)
    (f g : Real → Real) (hf : Integrable f μ) (hg : Integrable g μ)
    (δ : Real) (hδ : ∀ z ∈ Icc (0 : Real) 1, |f z - g z| ≤ δ) :
    |(∫ z, f z ∂μ) - (∫ z, g z ∂μ)| ≤ δ * μ.real univ := by
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hs] with z hz
  rw [Real.norm_eq_abs]
  exact hδ z hz
