-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_error_bernstein_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:52:47.647011+00:00
-- url     : https://prove2.me/submissions/34be7d22-8762-4cea-a769-40fbbe399bf6

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_ae.hex_f7.Thm_FoundationsML_ModelSelection_holdout_error_multiplicative_chernoff_upper
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le

open MeasureTheory ProbabilityTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | EmpiricalError S c h ≤ GeneralizationError D c h +
          Real.sqrt (2 * GeneralizationError D c h * Real.log (1 / δ) / m) +
          Real.log (1 / δ) / m}).toReal := by
  classical
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R := GeneralizationError D c h with hR
  set L := Real.log (1 / δ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  apply prob_ge_one_sub_of_compl_le μ _ δ hδ0.le
  rcases hR0.eq_or_lt with hR0' | hRpos
  · -- `R = 0`: the disagreement set is `D`-null, so a.s. no sample point is misclassified
    have hDA : D {x | h x ≠ c x} = 0 := by
      have h1 : (D {x | h x ≠ c x}).toReal = 0 := by rw [hR0', hR]; rfl
      rcases (ENNReal.toReal_eq_zero_iff _).1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 (measure_ne_top _ _)
    have hsub : {S : Fin m → X | EmpiricalError S c h ≤ R + Real.sqrt (2 * R * L / m) + L / m}ᶜ ⊆
        ⋃ i : Fin m, (fun S : Fin m → X => S i) ⁻¹' {x | h x ≠ c x} := by
      intro S hS
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hS
      by_contra hno
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_setOf_eq, not_exists, not_not] at hno
      have : EmpiricalError S c h = 0 := by
        unfold EmpiricalError
        rw [Finset.filter_false_of_mem (fun i _ => not_not.2 (hno i))]
        simp
      rw [this, ← hR0'] at hS
      simp only [mul_zero, zero_mul, zero_div, Real.sqrt_zero, zero_add, add_zero] at hS
      have : 0 ≤ L / m := by positivity
      linarith
    have hnull : μ (⋃ i : Fin m, (fun S : Fin m → X => S i) ⁻¹' {x | h x ≠ c x}) = 0 := by
      apply measure_iUnion_null
      intro i
      rw [(measurePreserving_eval (fun _ : Fin m => D) i).measure_preimage hA.nullMeasurableSet]
      exact hDA
    calc μ _ ≤ μ (⋃ i : Fin m, (fun S : Fin m → X => S i) ⁻¹' {x | h x ≠ c x}) :=
          measure_mono hsub
      _ = 0 := hnull
      _ ≤ _ := zero_le
  · set s := Real.sqrt (2 * R * L / m) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 2 * R * L / m := Real.sq_sqrt (by positivity)
    set ε := s + L / m with hε
    have hε0 : 0 ≤ ε := by positivity
    set γ := ε / R with hγ
    have hγ0 : 0 ≤ γ := by positivity
    have hγR : γ * R = ε := by rw [hγ]; field_simp
    have key : L * (2 * R + ε) ≤ m * ε ^ 2 := by
      have e : (m : ℝ) * ε ^ 2 = m * s ^ 2 + 2 * s * L + L ^ 2 / m := by
        rw [hε]; field_simp; ring
      rw [e, hs2]
      have e2 : (m : ℝ) * (2 * R * L / m) = 2 * R * L := by field_simp
      rw [e2, hε]
      have e3 : L * (2 * R + (s + L / m)) = 2 * R * L + s * L + L ^ 2 / m := by ring
      rw [e3]
      nlinarith [mul_nonneg hs0 hL0]
    have hexp : Real.exp (-(m * R * γ ^ 2 / (2 + γ))) ≤ δ := by
      have hLle : L ≤ m * R * γ ^ 2 / (2 + γ) := by
        rw [le_div_iff₀ (by positivity)]
        apply le_of_mul_le_mul_right _ hRpos
        have e4 : L * (2 + γ) * R = L * (2 * R + γ * R) := by ring
        have e5 : (m : ℝ) * R * γ ^ 2 * R = m * (γ * R) ^ 2 := by ring
        rw [e4, e5, hγR]
        exact key
      calc Real.exp (-(m * R * γ ^ 2 / (2 + γ))) ≤ Real.exp (-L) :=
            Real.exp_le_exp.2 (by linarith)
        _ = δ := by
            rw [hL, Real.log_div (by norm_num) hδ0.ne', Real.log_one, zero_sub, neg_neg,
              Real.exp_log hδ0]
    have hT := holdout_error_multiplicative_chernoff_upper D c h hA m hm γ hγ0
    have hsub : {S : Fin m → X | EmpiricalError S c h ≤ R + s + L / m}ᶜ ⊆
        {S : Fin m → X | (1 + γ) * R ≤ EmpiricalError S c h} := by
      intro S hS
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hS ⊢
      have : (1 + γ) * R = R + ε := by rw [add_mul, one_mul, hγR]
      rw [this, hε]
      linarith
    calc μ {S : Fin m → X | EmpiricalError S c h ≤ R + s + L / m}ᶜ
        ≤ μ {S : Fin m → X | (1 + γ) * R ≤ EmpiricalError S c h} := measure_mono hsub
      _ ≤ ENNReal.ofReal δ := by
          rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ0.le]
          exact hT.trans hexp
