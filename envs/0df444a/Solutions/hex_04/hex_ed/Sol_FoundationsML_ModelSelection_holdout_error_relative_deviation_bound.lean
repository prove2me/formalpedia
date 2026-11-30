-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_error_relative_deviation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:50:11.916817+00:00
-- url     : https://prove2.me/submissions/816267a0-6684-427e-8f05-d4ab6b6153af

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_48.hex_d6.Thm_FoundationsML_ModelSelection_holdout_error_multiplicative_chernoff_lower
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le

open MeasureTheory ProbabilityTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | GeneralizationError D c h ≤ EmpiricalError S c h +
          Real.sqrt (2 * GeneralizationError D c h * Real.log (1 / δ) / m)}).toReal := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R := GeneralizationError D c h with hR
  set L := Real.log (1 / δ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  apply prob_ge_one_sub_of_compl_le μ _ δ hδ0.le
  rcases hR0.eq_or_lt with hR0' | hRpos
  · -- `R = 0`: the failure event is empty
    have : {S | R ≤ EmpiricalError S c h + Real.sqrt (2 * R * L / m)}ᶜ = (∅ : Set (Fin m → X)) := by
      ext S
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
        not_not]
      rw [← hR0']
      simp only [mul_zero, zero_mul, zero_div, Real.sqrt_zero, add_zero]
      unfold EmpiricalError
      positivity
    rw [this, measure_empty]; exact zero_le
  · set γ := Real.sqrt (2 * L / (m * R)) with hγ
    have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
    have hγsq : γ ^ 2 = 2 * L / (m * R) := Real.sq_sqrt (by positivity)
    have hγR : γ * R = Real.sqrt (2 * R * L / m) := by
      rw [← Real.sqrt_sq (mul_nonneg hγ0 hR0)]
      congr 1
      rw [mul_pow, hγsq]
      field_simp
    have hexp : Real.exp (-(m * R * γ ^ 2 / 2)) = δ := by
      rw [hγsq]
      have : (m : ℝ) * R * (2 * L / (m * R)) / 2 = L := by field_simp
      rw [this, hL, Real.log_div (by norm_num) hδ0.ne', Real.log_one, zero_sub, neg_neg,
        Real.exp_log hδ0]
    have hT := holdout_error_multiplicative_chernoff_lower D c h hA m hm γ hγ0
    rw [hexp] at hT
    have hsub : {S : Fin m → X | R ≤ EmpiricalError S c h + Real.sqrt (2 * R * L / m)}ᶜ ⊆
        {S : Fin m → X | EmpiricalError S c h ≤ (1 - γ) * R} := by
      intro S hS
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hS ⊢
      rw [← hγR] at hS
      nlinarith
    calc μ {S | R ≤ EmpiricalError S c h + Real.sqrt (2 * R * L / m)}ᶜ
        ≤ μ {S | EmpiricalError S c h ≤ (1 - γ) * R} := measure_mono hsub
      _ ≤ ENNReal.ofReal δ := by
          rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ0.le]; exact hT
