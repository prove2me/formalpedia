-- Prove2me | solution 1 for Mata2024.Bridges.conditionedRawValidEvent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:47:32.363706+00:00
-- url     : https://prove2.me/submissions/9c22b323-5dd0-4e34-a51e-e99e1f0b36de

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω A U : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace U]
    (P : Measure Ω) (T : Set Ω)
    (μ : Measure A) (ν : Measure U) [SFinite ν]
    (X : Ω→A×U) (hX : Measurable X) (hLaw : (P.restrict T).map X = μ.prod ν)
    (K : Set (A×U)) (hmK : MeasurableSet K)
    (h : ∀ᵐ ω ∂P.restrict T, X ω ∈ K) :
    ∀ᵐ a ∂μ, ∀ᵐ u ∂ν, (a,u) ∈ K := by
  have H := (ae_map_iff hX.aemeasurable hmK).mpr h
  rw [hLaw] at H
  exact (Measure.ae_prod_iff_ae_ae hmK).mp H
