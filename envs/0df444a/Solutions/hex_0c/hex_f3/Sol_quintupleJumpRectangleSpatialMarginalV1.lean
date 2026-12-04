-- Prove2me | solution 1 for quintupleJumpRectangleSpatialMarginalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:50:26.478653+00:00
-- url     : https://prove2.me/submissions/2b13ec98-d62e-4e34-a7ad-c8c04ec1aaae

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem integrateBivariateMeasureOverHeightMarginalV1
    (M : Measure (NNReal × ℝ)) (S : Set ℝ) (g : ℝ → ENNReal)
    (hS : MeasurableSet S) (hg : Measurable g) :
    (∫⁻ p : NNReal × ℝ in Prod.snd ⁻¹' S, g p.2 ∂M) =
      ∫⁻ y : ℝ in S, g y ∂(Measure.map Prod.snd M) := by
  rw [← lintegral_indicator (hS.preimage measurable_snd),← lintegral_indicator hS]
  rw [lintegral_map' (hg.indicator hS).aemeasurable measurable_snd.aemeasurable]
  apply lintegral_congr
  intro p
  rfl

private theorem quintupleRectangleSpatialHeightMarginalV1
    (U Uhat : Measure (NNReal × ℝ)) [SFinite Uhat]
    (x : ℝ) (K : ℝ → ℝ → ENNReal)
    (hK : Measurable (Function.uncurry K)) :
    (∫⁻ sh : NNReal × ℝ in {sh : NNReal × ℝ | 0 ≤ sh.2 ∧ sh.2 ≤ x},
        (∫⁻ tz : NNReal × ℝ in {tz : NNReal × ℝ | 0 ≤ tz.2},
          K sh.2 tz.2 ∂Uhat) ∂U) =
      ∫⁻ h : ℝ in Icc 0 x,
        (∫⁻ d : ℝ in Ici 0, K h d ∂(Measure.map Prod.snd Uhat)) ∂(Measure.map Prod.snd U) := by
  have hs (h : ℝ) : Measurable (K h) := hK.comp (measurable_const.prodMk measurable_id)
  have hi (h : ℝ) :
      (∫⁻ tz : NNReal × ℝ in {tz : NNReal × ℝ | 0 ≤ tz.2}, K h tz.2 ∂Uhat) =
        ∫⁻ d : ℝ in Ici 0, K h d ∂(Measure.map Prod.snd Uhat) :=
    integrateBivariateMeasureOverHeightMarginalV1 Uhat (Ici 0) (K h) measurableSet_Ici (hs h)
  simp_rw [hi]
  have hm : Measurable (fun h : ℝ =>
      ∫⁻ d : ℝ in Ici 0, K h d ∂(Measure.map Prod.snd Uhat)) := hK.lintegral_prod_right
  exact integrateBivariateMeasureOverHeightMarginalV1 U (Icc 0 x) _ measurableSet_Icc hm

private theorem measurableTranslatedJumpMarkKernelV1
    (Pi : Measure ℝ) [SFinite Pi] (x : ℝ) (Au Av Ay : Set ℝ)
    (hu : MeasurableSet Au) (hv : MeasurableSet Av) (hy : MeasurableSet Ay) :
    Measurable ({hd : ℝ × ℝ | x-hd.1 ∈ Ay ∧ x-hd.1+hd.2 ∈ Av}.indicator
      (fun hd : ℝ × ℝ => Pi {z : ℝ | 0 < z-(x-hd.1+hd.2) ∧ z-(x-hd.1+hd.2) ∈ Au})) := by
  classical
  let W (hd : ℝ × ℝ) := x-hd.1+hd.2
  let Z (p : (ℝ × ℝ) × ℝ) := p.2 - W p.1
  have hZ : Measurable Z := by dsimp [Z,W]; fun_prop
  let E : Set ((ℝ × ℝ) × ℝ) := {p | 0 < Z p ∧ Z p ∈ Au}
  have hE : MeasurableSet E := (measurableSet_lt measurable_const hZ).inter (hZ hu)
  have h3 : Measurable (fun hd : ℝ × ℝ => Pi {z : ℝ | 0 < z-W hd ∧ z-W hd ∈ Au}) := by
    exact measurable_measure_prodMk_left (ν := Pi) hE
  exact h3.indicator ((hy.preimage (by fun_prop : Measurable (fun hd : ℝ × ℝ => x-hd.1))).inter
    (hv.preimage (by fun_prop : Measurable (fun hd : ℝ × ℝ => x-hd.1+hd.2))))

open Classical in
theorem solution
    (U D : Measure (NNReal × ℝ)) [SFinite D] (Pi : Measure ℝ) [SFinite Pi]
    (x : ℝ) (Au Av Ay : Set ℝ) (hu : MeasurableSet Au)
    (hv : MeasurableSet Av) (hy : MeasurableSet Ay) :
    let K (h d : ℝ) := if x-h ∈ Ay ∧ x-h+d ∈ Av then
      Pi {z : ℝ | 0 < z-(x-h+d) ∧ z-(x-h+d) ∈ Au} else 0
    (∫⁻ sh : NNReal × ℝ in {sh : NNReal × ℝ | 0 ≤ sh.2 ∧ sh.2 ≤ x},
        (∫⁻ tz : NNReal × ℝ in {tz : NNReal × ℝ | 0 ≤ tz.2}, K sh.2 tz.2 ∂D) ∂U) =
      ∫⁻ h : ℝ in Icc 0 x,
        (∫⁻ d : ℝ in Ici 0, K h d ∂(Measure.map Prod.snd D)) ∂(Measure.map Prod.snd U) := by
  dsimp only
  let K (h d : ℝ) := if x-h ∈ Ay ∧ x-h+d ∈ Av then
    Pi {z : ℝ | 0 < z-(x-h+d) ∧ z-(x-h+d) ∈ Au} else 0
  refine quintupleRectangleSpatialHeightMarginalV1 U D x K ?_
  change Measurable (fun p : ℝ × ℝ => K p.1 p.2)
  convert measurableTranslatedJumpMarkKernelV1 Pi x Au Av Ay hu hv hy using 1
  funext p
  simp only [K,Set.indicator_apply,mem_setOf_eq]
