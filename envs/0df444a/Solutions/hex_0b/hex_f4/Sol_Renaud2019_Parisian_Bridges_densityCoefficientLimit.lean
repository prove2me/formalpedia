-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.densityCoefficientLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:52:04.55+00:00
-- url     : https://prove2.me/submissions/9b8241c1-a497-4904-8fde-ef08affe513a

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem solution {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (A B : E → ℝ) (hA : Measurable A) (hB : Measurable B)
    (F : E → ℝ≥0∞) (hF : Measurable F) (hF1 : ∀ᵐ y ∂μ, F y ≤ 1)
    (C : ℝ) (hC : ∀ᵐ y ∂μ, 0 ≤ A y ∧ A y ≤ C ∧ 0 ≤ B y)
    (s : ℕ → ℝ) (ss : ℝ) (hs : Tendsto s atTop (𝓝 ss)) (hs1 : ∀ n, s n ≤ 1) :
    Tendsto (fun n => ∫⁻ y, ENNReal.ofReal (s n*A y-B y)*F y ∂μ) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (ss*A y-B y)*F y ∂μ)) := by
  apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal C)
  · exact Eventually.of_forall (fun n =>
      (((measurable_const.mul hA).sub hB).ennreal_ofReal.mul hF))
  · apply Eventually.of_forall
    intro n
    filter_upwards [hC,hF1] with y hy hyF
    calc
      _ ≤ ENNReal.ofReal (s n*A y-B y) * 1 := mul_le_mul_right hyF _
      _ ≤ ENNReal.ofReal C := by
        rw [mul_one]
        apply ENNReal.ofReal_le_ofReal
        have h := mul_le_mul_of_nonneg_right (hs1 n) hy.1
        linarith [hy.2.1,hy.2.2]
  · simp only [lintegral_const, ne_eq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ)
  · filter_upwards [hF1] with y hy
    exact ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hs.mul_const (A y)).sub_const (B y))) (Or.inr (ne_of_lt (hy.trans_lt ENNReal.one_lt_top)))
