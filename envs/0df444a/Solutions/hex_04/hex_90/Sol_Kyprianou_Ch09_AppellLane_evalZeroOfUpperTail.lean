-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.evalZeroOfUpperTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:26:16.702375+00:00
-- url     : https://prove2.me/submissions/379d537b-0f58-4ca6-9e6f-4a5ea205dad2

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal

/-- For a centred averaging function, nonnegative upper-tail integrals force
a nonpositive value at the origin if every positive neighbourhood of zero
has positive mass and the law is supported on the nonnegative half-line. -/
theorem solution {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] (Y : S → ℝ) (f : ℝ → ℝ)
    (hY : AEMeasurable Y μ) (hY0 : ∀ᵐ s ∂μ, 0 ≤ Y s)
    (hsmall : ∀ a : ℝ, 0 < a → μ {s | Y s < a} ≠ 0)
    (hf : Continuous f) (hint : Integrable (fun s => f (Y s)) μ)
    (hmean : (∫ s, f (Y s) ∂μ) = 0)
    (hupper : ∀ a : ℝ, 0 < a →
      0 ≤ (∫ s, if a ≤ Y s then f (Y s) else 0 ∂μ)) :
    f 0 ≤ 0 := by
  by_contra! hpos
  let δ := f 0 / 2
  have hδ : 0 < δ := half_pos hpos
  obtain ⟨a, ha, hfa⟩ := Metric.continuousAt_iff.mp hf.continuousAt δ hδ
  let A : Set S := {s | hY.mk Y s < a}
  have hA : MeasurableSet A := measurableSet_lt hY.measurable_mk measurable_const
  have hA' : μ A = μ {s | Y s < a} := by
    apply measure_congr
    filter_upwards [hY.ae_eq_mk] with s hs
    change (hY.mk Y s < a) = (Y s < a)
    rw [hs]
  have hprob : 0 < (μ A).toReal := ENNReal.toReal_pos (by rw [hA']; exact hsmall a ha) (measure_ne_top μ A)
  let g : S → ℝ := fun s => f (Y s)
  have hlo : Integrable (A.indicator g) μ := hint.indicator hA
  have hhi : Integrable (Aᶜ.indicator g) μ := hint.indicator hA.compl
  have hpart : (∫ s, A.indicator g s ∂μ) + (∫ s, Aᶜ.indicator g s ∂μ) = 0 := by
    rw [← integral_add hlo hhi]
    convert hmean using 1
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by
      by_cases hs : s ∈ A <;> simp [hs, g]
  have hu : 0 ≤ ∫ s, Aᶜ.indicator g s ∂μ := by
    convert hupper a ha using 1
    apply integral_congr_ae
    filter_upwards [hY.ae_eq_mk] with s hs
    by_cases hsa : Y s < a
    · simp [A, g, ← hs, hsa, not_le.mpr hsa]
    · simp [A, g, ← hs, hsa, le_of_not_gt hsa]
  have hlow : A.indicator (fun _ => δ) ≤ᵐ[μ] A.indicator g := by
    filter_upwards [hY0, hY.ae_eq_mk] with s h0 hs
    by_cases hsa : Y s < a
    · have hdist : dist (Y s) 0 < a := by simpa [Real.dist_eq, abs_of_nonneg h0] using hsa
      have hb := hfa hdist
      rw [Real.dist_eq] at hb
      have hbound := (abs_lt.mp hb).1
      have hmem : s ∈ A := by simpa [A, ← hs] using hsa
      simp only [Set.indicator_of_mem hmem, g]
      dsimp [δ] at hbound ⊢
      linarith
    · have hnmem : s ∉ A := by simpa [A, ← hs] using hsa
      simp [Set.indicator_of_notMem hnmem]
  have hlo' := integral_mono_ae ((integrable_const δ).indicator hA) hlo hlow
  rw [integral_indicator hA, setIntegral_const] at hlo'
  have hpos' : 0 < δ * μ.real A := mul_pos hδ hprob
  rw [smul_eq_mul, mul_comm] at hlo'
  linarith
