-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_error_chebyshev_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:28:24.857932+00:00
-- url     : https://prove2.me/submissions/4dd353a3-1d17-47b5-9005-130bad9b626f

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_73.hex_59.Thm_FoundationsML_ModelSelection_empirical_error_mean_squared_deviation

open MeasureTheory

namespace FoundationsML.ModelSelection.CHBAux

lemma emp_eq_ind {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    EmpiricalError S c h =
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
  classical
  unfold EmpiricalError
  congr 1
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma emp_meas {X Y : Type*} [MeasurableSpace X] (c h : X → Y)
    (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) :
    Measurable (fun S : Fin m → X => EmpiricalError S c h) := by
  have : (fun S : Fin m → X => EmpiricalError S c h) = fun S =>
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
    funext S; exact emp_eq_ind S c h
  rw [this]
  refine Measurable.div_const (Finset.measurable_sum _ (fun i _ => ?_)) _
  exact (measurable_one.indicator hA).comp (measurable_pi_apply i)

lemma emp_mem01 {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    0 ≤ EmpiricalError S c h ∧ EmpiricalError S c h ≤ 1 := by
  classical
  refine ⟨by unfold EmpiricalError; positivity, ?_⟩
  unfold EmpiricalError
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · rw [div_le_one (by exact_mod_cast hm)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

end FoundationsML.ModelSelection.CHBAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.CHBAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (ε : ℝ) (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin m => D)
        {S | ε ≤ |EmpiricalError S c h - GeneralizationError D c h|}).toReal ≤
      GeneralizationError D c h * (1 - GeneralizationError D c h) / (m * ε ^ 2) ∧
    (Measure.pi (fun _ : Fin m => D)
        {S | ε ≤ |EmpiricalError S c h - GeneralizationError D c h|}).toReal ≤
      1 / (4 * m * ε ^ 2) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R := GeneralizationError D c h with hR
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hR01 : 0 ≤ R ∧ R ≤ 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    rw [hR, GeneralizationError]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  set f : (Fin m → X) → ℝ := fun S => (EmpiricalError S c h - R) ^ 2 with hf
  have hfm : Measurable f := ((emp_meas c h hA m).sub_const R).pow_const 2
  have hfint : Integrable f μ := by
    refine Integrable.of_bound hfm.aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro S
    have h1 := emp_mem01 S c h
    rw [hf, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall (fun S => sq_nonneg (EmpiricalError S c h - R))) hfint (ε ^ 2)
  have hset : {S | ε ≤ |EmpiricalError S c h - R|} = {S | ε ^ 2 ≤ f S} := by
    ext S
    simp only [Set.mem_setOf_eq, hf]
    rw [← sq_abs (EmpiricalError S c h - R)]
    constructor
    · intro hS; nlinarith
    · intro hS
      by_contra hlt; push_neg at hlt
      nlinarith [abs_nonneg (EmpiricalError S c h - R)]
  have hvar := empirical_error_mean_squared_deviation D c h hA m hm
  rw [← hR] at hvar
  rw [← hset, hvar, Measure.real] at hMarkov
  have hε2 : 0 < ε ^ 2 := by positivity
  have hmain : (μ {S | ε ≤ |EmpiricalError S c h - R|}).toReal ≤ R * (1 - R) / (m * ε ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc (μ {S | ε ≤ |EmpiricalError S c h - R|}).toReal * (m * ε ^ 2)
        = m * (ε ^ 2 * (μ {S | ε ≤ |EmpiricalError S c h - R|}).toReal) := by ring
      _ ≤ m * (R * (1 - R) / m) := mul_le_mul_of_nonneg_left hMarkov hmr.le
      _ = R * (1 - R) := by field_simp
  refine ⟨hmain, hmain.trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : R * (1 - R) ≤ 1 / 4 := by nlinarith [sq_nonneg (R - 1 / 2)]
  have hp : 0 < (m : ℝ) * ε ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right this hp.le]
