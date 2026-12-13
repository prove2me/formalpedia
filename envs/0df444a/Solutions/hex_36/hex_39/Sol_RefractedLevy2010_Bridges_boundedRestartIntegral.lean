-- Prove2me | solution 1 for RefractedLevy2010.Bridges.boundedRestartIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:10:22.088012+00:00
-- url     : https://prove2.me/submissions/b1bd158f-3f5f-4f75-bde5-0326d5b18110

import Mathlib
open MeasureTheory Set Filter
noncomputable section

theorem solution {Ω H Z : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Z]
    (P : Measure Ω) [IsFiniteMeasure P] (Q : Measure Z) [IsFiniteMeasure Q]
    (B : Ω → H) (Y : Ω → Z) (hB : Measurable B) (hY : Measurable Y)
    (hLaw : Measure.map (fun ω => (B ω,Y ω)) P = (P.map B).prod Q)
    (g : H × Z → ℝ) (hg : Measurable g) (hgb : ∀ p, ‖g p‖ ≤ 1) :
    (∫ ω, g (B ω,Y ω) ∂P) = ∫ ω, (∫ z, g (B ω,z) ∂Q) ∂P := by
  haveI : IsFiniteMeasure (P.map B) := Measure.isFiniteMeasure_map P B
  have hI : Integrable g ((P.map B).prod Q) :=
    (integrable_const (1 : ℝ)).mono hg.aestronglyMeasurable
      (Eventually.of_forall fun p => by simpa using hgb p)
  have hM : Measurable (fun p : H => ∫ z, g (p,z) ∂Q) :=
    hg.stronglyMeasurable.integral_prod_right'.measurable
  calc
    _ = ∫ p, g p ∂(P.map (fun ω => (B ω,Y ω))) :=
      (integral_map (hB.prodMk hY).aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ p, g p ∂((P.map B).prod Q) := by rw [hLaw]
    _ = ∫ p, (∫ z, g (p,z) ∂Q) ∂(P.map B) := integral_prod _ hI
    _ = _ := integral_map hB.aemeasurable hM.aestronglyMeasurable
