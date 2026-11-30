-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateDiscountedCrossingTransferV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:29:57.643467+00:00
-- url     : https://prove2.me/submissions/73d23910-3d50-44b2-8bb1-507465e3b4cc

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Probability.ConditionalProbability
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem solution
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (Q : Measure Λ) (X Y : NNReal → Ω → ℝ)
    (U V : NNReal → Λ → ℝ) (H : (NNReal → ℝ × ℝ) → ENNReal)
    (hH : Measurable H) (hXY : AEMeasurable (fun w t => (X t w,Y t w)) P)
    (hUV : AEMeasurable (fun w t => (U t w,V t w)) Q)
    (hLaw : P.map (fun w t => (X t w,Y t w)) = Q.map (fun w t => (U t w,V t w))) :
    (∫⁻ w, H (fun t => (X t w,Y t w)) ∂P) =
    (∫⁻ w, H (fun t => (U t w,V t w)) ∂Q) := by
  calc
    _ = ∫⁻ f, H f ∂(P.map (fun w t => (X t w,Y t w))) :=
      (lintegral_map' hH.aemeasurable hXY).symm
    _ = ∫⁻ f, H f ∂(Q.map (fun w t => (U t w,V t w))) := by rw [hLaw]
    _ = _ := lintegral_map' hH.aemeasurable hUV

