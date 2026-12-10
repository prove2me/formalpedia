-- Prove2me | solution 1 for Mata2024.Bridges.lintegralMappedSections
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:37:33.443631+00:00
-- url     : https://prove2.me/submissions/f81101f2-13f7-426c-ba37-9ed835f8af41

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω U A : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace A]
    (P : Measure Ω) (X : Ω→U) (hX : Measurable X)
    (F : A×U→ℝ≥0∞) (hF : Measurable F) (a : A) :
    (∫⁻ u,F (a,u) ∂P.map X) = ∫⁻ ω,F (a,X ω) ∂P := by
  exact lintegral_map (hF.comp (measurable_const.prodMk measurable_id)) hX
