-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.finite_exit_of_finite_killed_occupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:25:02.411534+00:00
-- url     : https://prove2.me/submissions/bc28022a-de1e-45b9-8240-e8ae46c03b4f

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal

theorem solution {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (μ : Measure T) (hμ : μ univ = ⊤)
    (t : T → ℝ≥0) (τ : Ω → ℝ≥0∞)
    (hfin : (∫⁻ u, P {w | (t u : ℝ≥0∞) < τ w} ∂μ) < ⊤) :
    ∀ᵐ w ∂P, τ w ≠ ⊤ := by
  let N := {w | τ w = ⊤}
  have hle : (∫⁻ _ : T, P N ∂μ) ≤ ∫⁻ u, P {w | (t u : ℝ≥0∞) < τ w} ∂μ := by
    apply lintegral_mono
    intro u
    apply measure_mono
    intro w hw
    change τ w = ⊤ at hw
    change (t u : ℝ≥0∞) < τ w
    rw [hw]
    exact ENNReal.coe_lt_top
  have h0 : P N = 0 := by
    by_contra hn
    have hbad := hle.trans_lt hfin
    rw [lintegral_const, hμ, ENNReal.mul_top hn] at hbad
    exact (lt_irrefl _ hbad)
  exact ae_iff.mpr (by simpa [N] using h0)
