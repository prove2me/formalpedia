-- Prove2me | solution 1 for RefractedLevy2010.Bridges.boundedConcentrationCos
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:04:14.088982+00:00
-- url     : https://prove2.me/submissions/2177a806-883a-4809-b637-7c50c991480c

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y) (C ξ : ℝ)
    (hξ : ξ ∈ Icc 0 (1/(|C|+1)))
    (ht : ENNReal.ofReal (3/4 : ℝ) < P {ω | |Y ω| ≤ C}) :
    (1/8 : ℝ) < ∫ ω, Real.cos (ξ*Y ω) ∂P := by
  let d : ℝ := 1/(|C|+1)
  have hd : 0 < d := by dsimp [d]; positivity
  let E : Set Ω := {ω | |Y ω| ≤ C}
  have hE : MeasurableSet E := measurableSet_le (hY).abs measurable_const
  have hE' : (3/4 : ℝ) < P.real E := by
    have H := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top P E)).2 ht
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ (3/4 : ℝ) by norm_num),measureReal_def] using H
  let g : Ω → ℝ := fun ω => Real.cos (ξ * Y ω)
  let f : Ω → ℝ := fun ω => (3/2 : ℝ) * E.indicator (fun _ => (1 : ℝ)) ω - 1
  have hgi : Integrable g P := (integrable_const (1 : ℝ)).mono
    ((measurable_const.mul (hY)).cos.aestronglyMeasurable)
    (Eventually.of_forall fun ω => by simpa [g,Real.norm_eq_abs] using Real.abs_cos_le_one (ξ * Y ω))
  have hfi : Integrable f P :=
    ((integrable_const (1 : ℝ)).indicator hE |>.const_mul (3/2 : ℝ)).sub (integrable_const 1)
  have hfg (ω : Ω) : f ω ≤ g ω := by
    by_cases hω : ω ∈ E
    · have hω' : |Y ω| ≤ C := hω
      have hbound : |ξ * Y ω| ≤ 1 := by
        rw [abs_mul,abs_of_nonneg hξ.1]
        refine (mul_le_mul hξ.2 (hω'.trans (le_abs_self C)) (abs_nonneg _) hd.le).trans ?_
        have H : 0 < |C|+1 := by positivity
        rw [one_div,mul_comm,← div_eq_mul_inv]
        exact (div_le_one H).2 (by linarith)
      have hcos : (1/2 : ℝ) ≤ Real.cos (ξ*Y ω) := by
        have hq : (ξ*Y ω)^2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (ξ*Y ω)]
        linarith [Real.one_sub_sq_div_two_le_cos (x := ξ*Y ω)]
      change (3/2 : ℝ) * E.indicator (fun _ => (1 : ℝ)) ω - 1 ≤ _
      rw [indicator_of_mem hω]
      dsimp [g]
      linarith
    · simpa [f,g,hω] using Real.neg_one_le_cos (ξ * Y ω)
  have hmono := integral_mono hfi hgi hfg
  have hfI : (∫ ω, f ω ∂P) = (3/2 : ℝ)*P.real E-1 := by
    unfold f
    rw [integral_sub (((integrable_const (1 : ℝ)).indicator hE).const_mul _) (integrable_const _),
      integral_const_mul]
    change (3/2 : ℝ) * (∫ ω, E.indicator (1 : Ω → ℝ) ω ∂P) - _ = _
    rw [integral_indicator_one hE]
    simp
  rw [hfI] at hmono
  change (3/2 : ℝ)*P.real E-1 ≤ ∫ ω, Real.cos (ξ*Y ω) ∂P at hmono
  linarith
