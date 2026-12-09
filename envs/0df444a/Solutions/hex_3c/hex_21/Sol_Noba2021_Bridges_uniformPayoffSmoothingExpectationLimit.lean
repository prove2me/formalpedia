-- Prove2me | solution 1 for Noba2021.Bridges.uniformPayoffSmoothingExpectationLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:10:03.587199+00:00
-- url     : https://prove2.me/submissions/7680eaec-a582-4666-839a-df79b4134ca8

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (V : Ω → ℝ) (w : ℝ → ℝ) (G : ℕ → ℝ → ℝ)
    (hW : Integrable (fun ω => w (V ω)) P)
    (hG : ∀ n, AEStronglyMeasurable (fun ω => G n (V ω)) P)
    (C : ℕ → ℝ) (hC : Tendsto C atTop (𝓝 0)) (h : ∀ n, ∀ᵐ ω ∂P, |G n (V ω)-w (V ω)|≤C n) :
    Tendsto (fun n => ∫ ω,G n (V ω) ∂P) atTop (𝓝 (∫ ω,w (V ω) ∂P)) := by
  have H (n : ℕ) : |(∫ ω,G n (V ω) ∂P)-(∫ ω,w (V ω) ∂P)|≤C n := by
    have H' : Integrable (fun ω => G n (V ω)-w (V ω)) P :=
      Integrable.of_bound ((hG n).sub hW.aestronglyMeasurable) (C n)
        ((h n).mono (by intro ω ho; simpa only [Real.norm_eq_abs] using ho))
    have hI : Integrable (fun ω => G n (V ω)) P := by
      have E : (fun ω => (G n (V ω)-w (V ω))+w (V ω))=(fun ω => G n (V ω)) :=
        funext (fun ω => sub_add_cancel _ _)
      rw [← E]
      exact H'.add hW
    rw [← integral_sub hI hW,← Real.norm_eq_abs]
    have hh := norm_integral_le_of_norm_le (f:=fun ω => G n (V ω)-w (V ω)) (integrable_const (μ:=P) (C n))
      ((h n).mono (by intro ω ho; simpa only [Real.norm_eq_abs] using ho))
    simpa only [integral_const,probReal_univ,one_smul] using hh
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [hC.eventually (gt_mem_nhds hη)] with n hn
  rw [Real.dist_eq]
  exact (H n).trans_lt hn
