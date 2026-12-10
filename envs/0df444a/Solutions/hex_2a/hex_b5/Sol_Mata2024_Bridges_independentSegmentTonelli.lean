-- Prove2me | solution 1 for Mata2024.Bridges.independentSegmentTonelli
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:34:20.493409+00:00
-- url     : https://prove2.me/submissions/2d59c994-a99c-46a2-a1a9-16a92de4c1d8

import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → A) (H : Ω → B)
    (hY : Measurable Y) (hH : Measurable H) (hI : IndepFun Y H P)
    (w : B → ℝ≥0∞) (hw : Measurable w)
    (g : B × A → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω, w (H ω) * g (H ω,Y ω) ∂P) =
      ∫⁻ ω, w (H ω) * (∫⁻ a, g (H ω,a) ∂P.map Y) ∂P := by
  let ψ := fun z : B × A => w z.1 * g z
  have hmψ : Measurable ψ := (hw.comp measurable_fst).mul hg
  letI : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  letI : IsProbabilityMeasure (P.map H) := Measure.isProbabilityMeasure_map hH.aemeasurable
  have hprod := hI.symm.map_prod_eq_prod_map_map hH.aemeasurable hY.aemeasurable
  calc
    _ = ∫⁻ z, ψ z ∂P.map (fun ω => (H ω,Y ω)) :=
      (lintegral_map hmψ (hH.prodMk hY)).symm
    _ = ∫⁻ z, ψ z ∂(P.map H).prod (P.map Y) := by rw [hprod]
    _ = ∫⁻ b, ∫⁻ a, ψ (b,a) ∂P.map Y ∂P.map H := lintegral_prod _ hmψ.aemeasurable
    _ = ∫⁻ b, w b * (∫⁻ a, g (b,a) ∂P.map Y) ∂P.map H := by
      apply lintegral_congr
      intro b
      have hm : Measurable (fun a : A => g (b,a)) :=
        hg.comp (measurable_const.prodMk measurable_id)
      exact lintegral_const_mul (w b) hm
    _ = _ := lintegral_map (hw.mul hg.lintegral_prod_right') hH
