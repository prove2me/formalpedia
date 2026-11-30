-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_error_kl_test_set_bound_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:12:49.85259+00:00
-- url     : https://prove2.me/submissions/8789e358-8b6e-4e37-9b63-897ce2d51ac1

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_45.hex_8f.Thm_FoundationsML_ModelSelection_holdout_error_kl_chernoff_upper
import Theorems.hex_6d.hex_0b.Thm_FoundationsML_ModelSelection_zero_empirical_error_probability
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.MKJAux

lemma emp_eq_ind {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    EmpiricalError S c h =
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
  classical
  unfold EmpiricalError
  congr 1
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Probability that every sample point is misclassified: `P[R̂_S(h) = 1] = R(h)^m`. -/
lemma all_wrong_probability {X Y : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ)
    (hm : 0 < m) :
    (Measure.pi (fun _ : Fin m => D) {S | EmpiricalError S c h = 1}).toReal =
      GeneralizationError D c h ^ m := by
  classical
  -- complementary labelling problem: `h' ≠ c'` iff `h = c`
  set c' : X → Prop := fun x => h x = c x with hc'
  set h' : X → Prop := fun _ => False with hh'
  have hset : {x | h' x ≠ c' x} = {x | h x ≠ c x}ᶜ := by
    ext x; simp [hc', hh']
  have hA' : MeasurableSet {x | h' x ≠ c' x} := by rw [hset]; exact hA.compl
  have hZ := (zero_empirical_error_probability D c' h' hA' m).1
  have hgen : GeneralizationError D c' h' = 1 - GeneralizationError D c h := by
    unfold GeneralizationError
    rw [hset, prob_compl_eq_one_sub hA, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one]
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hcomp : ∀ S : Fin m → X, EmpiricalError S c' h' = 1 - EmpiricalError S c h := by
    intro S
    rw [emp_eq_ind, emp_eq_ind, hset]
    simp only [Set.indicator_compl, Pi.sub_apply, Pi.one_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  have hev : {S : Fin m → X | EmpiricalError S c h = 1} = {S | EmpiricalError S c' h' = 0} := by
    ext S
    simp only [Set.mem_setOf_eq, hcomp]
    constructor <;> intro H <;> linarith
  rw [hev, hZ, hgen]
  ring

end FoundationsML.ModelSelection.MKJAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.MKJAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (hR0 : 0 < GeneralizationError D c h) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | GeneralizationError D c h ≤ EmpiricalError S c h →
          EmpiricalError S c h * Real.log (EmpiricalError S c h / GeneralizationError D c h) +
            (1 - EmpiricalError S c h) *
              Real.log ((1 - EmpiricalError S c h) / (1 - GeneralizationError D c h)) ≤
            Real.log (1 / δ) / m}).toReal := by
  classical
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R := GeneralizationError D c h with hR
  set L := Real.log (1 / δ) with hL
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set kl : ℝ → ℝ := fun q => q * Real.log (q / R) + (1 - q) * Real.log ((1 - q) / (1 - R))
    with hkl
  have hexpL : Real.exp (-L) = δ := by
    rw [hL, Real.log_div (by norm_num) hδ0.ne', Real.log_one, zero_sub, neg_neg,
      Real.exp_log hδ0]
  have hemp_le : ∀ S : Fin m → X, EmpiricalError S c h ≤ 1 := by
    intro S; unfold EmpiricalError
    rw [div_le_one hmr]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  apply prob_ge_one_sub_of_compl_le μ _ δ hδ0.le
  set V := (Finset.range (m + 1)).filter
    (fun k : ℕ => R ≤ (k : ℝ) / m ∧ L / m < kl ((k : ℝ) / m)) with hV
  have hcard : ∀ S : Fin m → X, ∃ k ∈ Finset.range (m + 1), EmpiricalError S c h = (k : ℝ) / m := by
    intro S
    refine ⟨(Finset.univ.filter (fun i : Fin m => h (S i) ≠ c (S i))).card, ?_, rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hcompl : {S : Fin m → X | R ≤ EmpiricalError S c h →
      kl (EmpiricalError S c h) ≤ L / m}ᶜ =
      {S | ∃ k ∈ V, EmpiricalError S c h = (k : ℝ) / m} := by
    ext S
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, _root_.not_imp, not_le, hV, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨k, hk, hkS⟩ := hcard S
      exact ⟨k, ⟨hk, hkS ▸ h1, hkS ▸ h2⟩, hkS⟩
    · rintro ⟨k, ⟨_, h1, h2⟩, hkS⟩
      exact ⟨hkS ▸ h1, hkS ▸ h2⟩
  change μ {S : Fin m → X | R ≤ EmpiricalError S c h → kl (EmpiricalError S c h) ≤ L / m}ᶜ ≤ _
  rw [hcompl]
  rcases V.eq_empty_or_nonempty with hVe | hVne
  · have : {S : Fin m → X | ∃ k ∈ V, EmpiricalError S c h = (k : ℝ) / m} = ∅ := by
      ext S; simp [hVe]
    rw [this, measure_empty]; exact zero_le
  set k₀ := V.min' hVne with hk₀
  have hk₀V : k₀ ∈ V := V.min'_mem hVne
  rw [hV, Finset.mem_filter] at hk₀V
  obtain ⟨hk₀r, hRq₀, hq₀kl⟩ := hk₀V
  set q₀ : ℝ := (k₀ : ℝ) / m with hq₀
  have hsub : {S : Fin m → X | ∃ k ∈ V, EmpiricalError S c h = (k : ℝ) / m} ⊆
      {S | q₀ ≤ EmpiricalError S c h} := by
    rintro S ⟨k, hk, hkS⟩
    simp only [Set.mem_setOf_eq]
    rw [hkS, hq₀]
    apply div_le_div_of_nonneg_right _ hmr.le
    exact_mod_cast V.min'_le k hk
  have hq₀1 : q₀ ≤ 1 := by
    rw [hq₀, div_le_one hmr]
    have := Finset.mem_range.1 hk₀r
    exact_mod_cast Nat.lt_succ_iff.1 this
  have hbound : (μ {S : Fin m → X | q₀ ≤ EmpiricalError S c h}).toReal ≤ δ := by
    rcases hq₀1.lt_or_eq with hlt | h1
    · have hT := holdout_error_kl_chernoff_upper D c h hA m hm q₀ hR0 hRq₀ hlt
      refine hT.trans ?_
      rw [← hexpL]
      apply Real.exp_le_exp.2
      rw [div_lt_iff₀ hmr] at hq₀kl
      have : kl q₀ = q₀ * Real.log (q₀ / R) + (1 - q₀) * Real.log ((1 - q₀) / (1 - R)) := rfl
      linarith
    · -- `q₀ = 1`: every sample point misclassified
      have hsub1 : {S : Fin m → X | q₀ ≤ EmpiricalError S c h} ⊆
          {S | EmpiricalError S c h = 1} := by
        intro S hS
        simp only [Set.mem_setOf_eq] at hS ⊢
        have := hemp_le S
        linarith
      have hW := all_wrong_probability D c h hA m hm
      have hkl1 : kl q₀ = Real.log (1 / R) := by
        rw [hkl]; simp only [h1]; simp
      rw [hkl1] at hq₀kl
      calc (μ {S : Fin m → X | q₀ ≤ EmpiricalError S c h}).toReal
          ≤ (μ {S : Fin m → X | EmpiricalError S c h = 1}).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub1)
        _ = R ^ m := hW
        _ = Real.exp (-(m * Real.log (1 / R))) := by
            rw [one_div, Real.log_inv, mul_neg, neg_neg, ← Real.log_pow,
              Real.exp_log (pow_pos hR0 m)]
        _ ≤ Real.exp (-L) := by
            apply Real.exp_le_exp.2
            rw [div_lt_iff₀ hmr] at hq₀kl
            linarith
        _ = δ := hexpL
  calc μ {S : Fin m → X | ∃ k ∈ V, EmpiricalError S c h = (k : ℝ) / m}
      ≤ μ {S : Fin m → X | q₀ ≤ EmpiricalError S c h} := measure_mono hsub
    _ ≤ ENNReal.ofReal δ := by
        rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ0.le]; exact hbound
