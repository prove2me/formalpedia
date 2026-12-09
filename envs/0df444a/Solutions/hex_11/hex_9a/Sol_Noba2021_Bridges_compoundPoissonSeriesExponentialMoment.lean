-- Prove2me | solution 1 for Noba2021.Bridges.compoundPoissonSeriesExponentialMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:39:49.053323+00:00
-- url     : https://prove2.me/submissions/22e558e3-9d44-4da6-b55a-1d1f6ff3ed7a

import Theorems.hex_ce.hex_9c.Thm_Noba2021_Bridges_compoundPoissonProbabilitySeries
import Theorems.hex_74.hex_39.Thm_Noba2021_Bridges_convolutionExponentialMomentProduct
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0)
    (θ : ℝ) (M : ℝ) (hM : 0≤M)
    (hμ : (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂μ)=ENNReal.ofReal M) :
    let W : ℕ → Measure ℝ := fun n => Nat.rec (Measure.dirac 0) (fun _ m => m∗μ) n
    let N (n : ℕ) := ENNReal.ofReal (Real.exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ)) • W n
    (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂Measure.sum N)=ENNReal.ofReal (Real.exp ((r:ℝ)*(M-1))) := by
  dsimp only
  let R : ℝ := r
  let W : ℕ → Measure ℝ := fun n => Nat.rec (Measure.dirac 0) (fun _ m => m∗μ) n
  let c (n : ℕ) := Real.exp (-R)*R^n/(n.factorial:ℝ)
  let N (n : ℕ) := ENNReal.ofReal (c n) • W n
  let f (z : ℝ) := ENNReal.ofReal (Real.exp (θ*z))
  have hf : Measurable f := by unfold f; fun_prop
  have hc (n : ℕ) : 0≤c n := by unfold c R; positivity
  have hW (n : ℕ) : IsProbabilityMeasure (W n) := by
    induction n with
    | zero => change IsProbabilityMeasure (Measure.dirac (0:ℝ)); infer_instance
    | succ n ih =>
      letI : IsProbabilityMeasure (W n) := ih
      change IsProbabilityMeasure (W n∗μ)
      constructor
      change (Measure.map (fun p : ℝ × ℝ => p.1+p.2) ((W n).prod μ)) univ=1
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,← univ_prod_univ,
        Measure.prod_prod,ih.measure_univ,measure_univ,mul_one]
  have hE (n : ℕ) : (∫⁻ z, f z ∂W n)=ENNReal.ofReal (M^n) := by
    induction n with
    | zero => simp [W,f,lintegral_dirac' _ hf]
    | succ n ih =>
      letI : IsProbabilityMeasure (W n) := hW n
      letI : IsFiniteMeasure (W n) := ⟨by rw [(hW n).measure_univ]; exact ENNReal.one_lt_top⟩
      change (∫⁻ z, f z ∂(W n∗μ))=_
      have H := @Noba2021.Bridges.convolutionExponentialMomentProduct (W n) μ
        (by infer_instance) (by infer_instance) θ
      change (∫⁻ z, f z ∂(W n∗μ))=(∫⁻ z,f z ∂W n)*(∫⁻ z,f z ∂μ) at H
      rw [H,ih,hμ,pow_succ,ENNReal.ofReal_mul (pow_nonneg hM _)]
  change (∫⁻ z, f z ∂Measure.sum N)=_
  rw [lintegral_sum_measure]
  have hN (n : ℕ) : (∫⁻ z, f z ∂N n)=ENNReal.ofReal (c n*M^n) := by
    rw [show N n=ENNReal.ofReal (c n) • W n from rfl,lintegral_smul_measure,hE,
      ENNReal.ofReal_mul (hc n),smul_eq_mul]
  simp_rw [hN]
  have hS (n : ℕ) : c n*M^n=Real.exp (-R)*((R*M)^n/(n.factorial:ℝ)) := by
    unfold c
    rw [mul_pow]
    ring
  simp_rw [hS]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold R; positivity),tsum_mul_left,
    (NormedSpace.expSeries_div_hasSum_exp (R*M)).tsum_eq,← Real.exp_eq_exp_ℝ,
    ← Real.exp_add, show -R+R*M=R*(M-1) by ring]
  exact (NormedSpace.expSeries_div_summable (R*M)).mul_left _
