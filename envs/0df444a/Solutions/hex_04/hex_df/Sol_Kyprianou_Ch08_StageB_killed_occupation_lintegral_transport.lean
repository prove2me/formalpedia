-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.killed_occupation_lintegral_transport
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:16:30.694903+00:00
-- url     : https://prove2.me/submissions/206d88cd-fcca-4112-ab07-a6f8df6a0883

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal

theorem solution {T Ω E : Type} [MeasurableSpace T] [MeasurableSpace Ω]
    [MeasurableSpace E] (μ : Measure T) (P : Measure Ω) [SFinite P] (U : Measure E)
    (Y : T × Ω → E) (C : Set (T × Ω)) (k : T → ℝ≥0∞)
    (hY : Measurable Y) (hC : MeasurableSet C) (hk : Measurable k)
    (hU : ∀ A : Set E, MeasurableSet A → U A =
      ∫⁻ t, k t * P {ω | (t, ω) ∈ C ∧ Y (t,ω) ∈ A} ∂μ)
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y ∂U) =
      ∫⁻ t, k t * ∫⁻ ω, C.indicator (fun z => f (Y z)) (t,ω) ∂P ∂μ := by
  classical
  let K := C.indicator (fun p : T × Ω => k p.1)
  have hK : Measurable K := (hk.comp measurable_fst).indicator hC
  have hmap : U = Measure.map Y ((μ.prod P).withDensity K) := by
    ext A hA
    rw [Measure.map_apply hY hA, withDensity_apply _ (hY hA),
      ← lintegral_indicator (hY hA),
      lintegral_prod _ ((hK.indicator (hY hA)).aemeasurable), hU A hA]
    apply lintegral_congr
    intro t
    let B := {ω : Ω | (t,ω) ∈ C ∧ Y (t,ω) ∈ A}
    have hB : MeasurableSet B := (hC.preimage measurable_prodMk_left).inter
      ((hY.comp measurable_prodMk_left) hA)
    rw [← lintegral_indicator_const hB (k t)]
    apply lintegral_congr
    intro w
    simp only [K, B, Set.indicator, Set.mem_ofPred_eq, Set.mem_preimage]
    by_cases h₁ : (t,w) ∈ C <;> by_cases h₂ : Y (t,w) ∈ A <;> simp [h₁,h₂]
  have hFg : Measurable (fun z : T × Ω => f (Y z)) := hf.comp hY
  rw [hmap, lintegral_map hf hY, lintegral_withDensity_eq_lintegral_mul _ hK hFg]
  change (∫⁻ z, K z * f (Y z) ∂(μ.prod P)) = _
  have hM : Measurable (fun z => K z * f (Y z)) := hK.mul (hf.comp hY)
  rw [lintegral_prod _ hM.aemeasurable]
  apply lintegral_congr
  intro t
  have hFt : Measurable (fun ω : Ω => C.indicator (fun z => f (Y z)) (t,ω)) :=
    ((hf.comp hY).indicator hC).comp measurable_prodMk_left
  rw [← lintegral_const_mul _ hFt]
  apply lintegral_congr
  intro w
  by_cases hw : (t,w) ∈ C <;> simp [K, hw]
