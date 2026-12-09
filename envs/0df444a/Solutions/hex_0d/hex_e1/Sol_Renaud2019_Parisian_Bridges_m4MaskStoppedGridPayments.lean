-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4MaskStoppedGridPayments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:43:33.407156+00:00
-- url     : https://prove2.me/submissions/14e86753-5b80-4b74-879b-8a320cdfc964

import Theorems.hex_8f.hex_5b.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingPaymentPolicy
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Turn off all delayed-grid dividends on the event that the capped
recovery time did not recover. The event is available in each node's
stopped history, not required to be available before recovery. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (n : ℕ) (T : Fin n → Ω → ℝ≥0∞)
    (hT : ∀ i, IsStoppingTime 𝓕 (fun ω => (T i ω : WithTop ℝ≥0)))
    (d : Fin n → Ω → ℝ) (hd : ∀ i, Measurable[(hT i).measurableSpace] (d i))
    (hd0 : ∀ i ω, 0 ≤ d i ω) (E : Set Ω)
    (hE : ∀ i, MeasurableSet[(hT i).measurableSpace] E)
    (hF : ∀ (t : ℝ≥0) ω, ω ∈ E → (∑ i, if T i ω = (t:ℝ≥0∞) then d i ω else 0) ≤
      max 0 (x+L.X t ω-(∑ i, if T i ω < (t:ℝ≥0∞) then d i ω else 0))) :
    let D (t : ℝ≥0) (ω : Ω) := ∑ i, if T i ω < (t:ℝ≥0∞) then E.indicator (d i) ω else 0
    IsParisianPolicy L x D ∧
      ∀ ω, (dividendMeasure D ω).restrict (Ici (0:ℝ)) = Measure.sum (fun i =>
        if T i ω < ⊤ then ENNReal.ofReal (E.indicator (d i) ω) • Measure.dirac (T i ω).toReal else 0) := by
  let d' (i : Fin n) : Ω → ℝ := E.indicator (d i)
  have hd' (i : Fin n) : Measurable[(hT i).measurableSpace] (d' i) := (hd i).indicator (hE i)
  have h0 (i : Fin n) (ω : Ω) : 0 ≤ d' i ω := by
    by_cases h : ω ∈ E <;> simp [d',h,hd0]
  have hw (t : ℝ≥0) (ω : Ω) :
      (∑ i, if T i ω = (t:ℝ≥0∞) then d' i ω else 0) ≤
        max 0 (x+L.X t ω-(∑ i, if T i ω < (t:ℝ≥0∞) then d' i ω else 0)) := by
    by_cases h : ω ∈ E
    · simpa only [d',Set.indicator_of_mem h] using hF t ω h
    · have hZ (i : Fin n) : d' i ω = 0 := Set.indicator_of_notMem h _
      simp [hZ,le_max_left]
  exact Bridges.m4FiniteStoppingPaymentPolicy L x n T hT d' hd' h0 hw
