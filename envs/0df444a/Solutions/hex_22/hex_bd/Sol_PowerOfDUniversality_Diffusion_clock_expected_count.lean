-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.clock_expected_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:28:12.122076+00:00
-- url     : https://prove2.me/submissions/6d61e2f7-6cf9-4b2e-b451-5d58880045da

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.ClockAux

lemma lintegral_exp_neg (ρ θ : ℝ) (hρ : 0 < ρ) (hθ : 0 ≤ θ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(θ * x))) ∂(expMeasure ρ) = ENNReal.ofReal (ρ / (ρ + θ)) := by
  unfold expMeasure gammaMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (gammaPDF 1 ρ) from (measurable_gammaPDFReal 1 ρ).ennreal_ofReal)
    (by fun_prop)]
  have hpt : ∀ x, (gammaPDF 1 ρ * fun x => ENNReal.ofReal (Real.exp (-(θ * x)))) x =
      ENNReal.ofReal (ρ / (ρ + θ)) * exponentialPDF (ρ + θ) x := by
    intro x
    simp only [Pi.mul_apply]
    change exponentialPDF ρ x * _ = _
    rcases lt_or_ge x 0 with hx | hx
    · rw [exponentialPDF_of_neg hx, exponentialPDF_of_neg hx]; simp
    · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx, ← ENNReal.ofReal_mul
        (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have : ρ + θ ≠ 0 := by positivity
      rw [show -((ρ + θ) * x) = -(ρ * x) + -(θ * x) by ring, Real.exp_add]
      field_simp
  simp_rw [hpt]
  rw [lintegral_const_mul _
    (show Measurable (exponentialPDF (ρ + θ)) from (measurable_exponentialPDFReal _).ennreal_ofReal),
    lintegral_exponentialPDF_eq_one (by positivity), mul_one]

lemma lintegral_prod_exp (ρ θ : ℝ) (hρ : 0 < ρ) (hθ : 0 ≤ θ) (n : ℕ) :
    ∫⁻ e, ∏ i ∈ Finset.Icc 1 n, ENNReal.ofReal (Real.exp (-(θ * e i)))
      ∂(Measure.infinitePi fun _ : ℕ => expMeasure ρ) = ENNReal.ofReal (ρ / (ρ + θ)) ^ n := by
  have : IsProbabilityMeasure (expMeasure ρ) := isProbabilityMeasure_expMeasure hρ
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure ρ)
    (X := fun _ x => ENNReal.ofReal (Real.exp (-(θ * x)))) (fun _ => by fun_prop)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.Icc 1 n) _ hind
    (fun i => by fun_prop)]
  have h1 : ∀ i, ∫⁻ e, ENNReal.ofReal (Real.exp (-(θ * e i)))
      ∂(Measure.infinitePi fun _ : ℕ => expMeasure ρ) = ENNReal.ofReal (ρ / (ρ + θ)) := by
    intro i
    calc ∫⁻ e, ENNReal.ofReal (Real.exp (-(θ * e i)))
          ∂(Measure.infinitePi fun _ : ℕ => expMeasure ρ)
        = ∫⁻ x, ENNReal.ofReal (Real.exp (-(θ * x)))
          ∂((Measure.infinitePi fun _ : ℕ => expMeasure ρ).map (fun e => e i)) :=
          (lintegral_map (f := fun x => ENNReal.ofReal (Real.exp (-(θ * x)))) (by fun_prop)
            (measurable_pi_apply i)).symm
      _ = _ := by rw [Measure.infinitePi_map_eval, lintegral_exp_neg ρ θ hρ hθ]
  simp only [h1, Finset.prod_const, Nat.card_Icc, add_tsub_cancel_right]

lemma meas_le (ρ θ t : ℝ) (hρ : 0 < ρ) (hθ : 0 ≤ θ) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => expMeasure ρ)
      {e | BellWilliams2001.ThresholdPolicy.partialSum e n ≤ t} ≤
      ENNReal.ofReal (Real.exp (θ * t) * (ρ / (ρ + θ)) ^ n) := by
  set μ := Measure.infinitePi fun _ : ℕ => expMeasure ρ
  have hle : ∀ e : ℕ → ℝ, Set.indicator {e | BellWilliams2001.ThresholdPolicy.partialSum e n ≤ t}
      (fun _ => (1 : ℝ≥0∞)) e ≤ ENNReal.ofReal (Real.exp (θ * t)) *
        ∏ i ∈ Finset.Icc 1 n, ENNReal.ofReal (Real.exp (-(θ * e i))) := by
    intro e
    by_cases h : BellWilliams2001.ThresholdPolicy.partialSum e n ≤ t
    · rw [Set.indicator_of_mem (by exact h)]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add]
      rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
      unfold BellWilliams2001.ThresholdPolicy.partialSum at h
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      nlinarith
    · rw [Set.indicator_of_notMem (by exact h)]; exact bot_le
  have hmeas : MeasurableSet {e : ℕ → ℝ | BellWilliams2001.ThresholdPolicy.partialSum e n ≤ t} := by
    unfold BellWilliams2001.ThresholdPolicy.partialSum
    exact measurableSet_le (by fun_prop) measurable_const
  calc μ {e | BellWilliams2001.ThresholdPolicy.partialSum e n ≤ t}
      = ∫⁻ e, Set.indicator {e | BellWilliams2001.ThresholdPolicy.partialSum e n ≤ t}
          (fun _ => (1 : ℝ≥0∞)) e ∂μ := by rw [← lintegral_indicator_one hmeas]; rfl
    _ ≤ ∫⁻ e, ENNReal.ofReal (Real.exp (θ * t)) *
          ∏ i ∈ Finset.Icc 1 n, ENNReal.ofReal (Real.exp (-(θ * e i))) ∂μ := lintegral_mono hle
    _ = ENNReal.ofReal (Real.exp (θ * t)) * ENNReal.ofReal (ρ / (ρ + θ)) ^ n := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_prod_exp ρ θ hρ hθ n]
    _ = _ := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]

end PowerOfDUniversality.Diffusion.ClockAux

open PowerOfDUniversality.Diffusion.ClockAux

theorem solution (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) (ht : 0 ≤ t) :
    ∑' r : ℕ, (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure ρ)
      {e | BellWilliams2001.ThresholdPolicy.partialSum e (r + 1) ≤ t} ≤
      ENNReal.ofReal (Real.exp 1 * ρ * (t + 1)) := by
  set θ : ℝ := 1 / (t + 1) with hθdef
  have hθ : 0 < θ := by positivity
  set q : ℝ := ρ / (ρ + θ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  have hsum : Summable (fun r : ℕ => Real.exp (θ * t) * q ^ (r + 1)) :=
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (Real.exp (θ * t) * q)).congr
      (fun r => by ring)
  calc ∑' r : ℕ, (Measure.infinitePi fun _ : ℕ => expMeasure ρ)
        {e | BellWilliams2001.ThresholdPolicy.partialSum e (r + 1) ≤ t}
      ≤ ∑' r : ℕ, ENNReal.ofReal (Real.exp (θ * t) * q ^ (r + 1)) :=
        ENNReal.tsum_le_tsum (fun r => meas_le ρ θ t hρ hθ.le (r + 1))
    _ = ENNReal.ofReal (∑' r : ℕ, Real.exp (θ * t) * q ^ (r + 1)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity) hsum).symm
    _ ≤ ENNReal.ofReal (Real.exp 1 * ρ * (t + 1)) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : ∑' r : ℕ, Real.exp (θ * t) * q ^ (r + 1) =
            Real.exp (θ * t) * q * (1 - q)⁻¹ := by
          rw [← tsum_geometric_of_lt_one hq0 hq1, ← tsum_mul_left]
          congr 1; funext r; ring
        rw [h1]
        have h2 : q * (1 - q)⁻¹ = ρ * (t + 1) := by
          rw [hq, hθdef]
          have : (0 : ℝ) < t + 1 := by linarith
          field_simp
          ring
        rw [mul_assoc, h2]
        have h3 : Real.exp (θ * t) ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [hθdef, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
          linarith
        have : 0 ≤ ρ * (t + 1) := by positivity
        nlinarith
