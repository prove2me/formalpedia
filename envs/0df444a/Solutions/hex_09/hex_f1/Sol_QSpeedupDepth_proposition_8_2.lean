-- Prove2me | solution 1 for QSpeedupDepth.proposition_8_2
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T19:59:58.280236+00:00
-- url     : https://prove2.me/submissions/d99b3d81-698c-48d5-97d1-4f2d689d7aeb

import Mathlib

set_option autoImplicit false

open MeasureTheory

namespace QSpeedupDepth

/-- Auxiliary: integral of an indicator of a measurable set is its real measure. -/
theorem integral_indicator_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    ∫ ω, s.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real s := by
  rw [integral_indicator_const (1 : ℝ) hs]
  simp

/-- **Proposition 8.2** (arXiv:2608.19158v1, p. 32). If `p` is a random variable supported on `[0, 1]`,
`µ = E[p]` and `δ = Pr[|p − µ| ≥ ε]`, there are thresholds `b − a = ε/2` with
`min{Pr[p ≤ a], Pr[p ≥ b]} ≥ min{ε/2, δ/2}`.
Port of the finite-uniform proof `interval_to_mean`
(`Cleanup.lean`, formal-papers-2026/arxiv/2608.19158) to a general probability measure. -/
theorem proposition_8_2_proved {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → ℝ) (hp : Measurable p) (hp01 : ∀ ω, 0 ≤ p ω ∧ p ω ≤ 1) (ε : ℝ) :
    ∃ a b : ℝ, b - a = ε / 2 ∧
      min (ε / 2) (μ.real {ω | ε ≤ |p ω - ∫ ω', p ω' ∂μ|} / 2) ≤
        min (μ.real {ω | p ω ≤ a}) (μ.real {ω | b ≤ p ω}) := by
  have hInt : Integrable p μ := by
    refine Integrable.of_bound hp.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp01 ω).1]
      exact (hp01 ω).2
  set m : ℝ := ∫ ω', p ω' ∂μ with hm
  set δ : ℝ := μ.real {ω | ε ≤ |p ω - m|} with hδdef
  -- Integrability / integral of indicators of the half-line level sets.
  have hIndInt : ∀ s : Set Ω, MeasurableSet s → Integrable (s.indicator (fun _ => (1 : ℝ))) μ :=
    fun s hs ↦ (integrable_const (1 : ℝ)).indicator hs
  by_cases hbad : ε ≤ 0 ∨ δ = 0
  · refine ⟨0, ε / 2, by ring, ?_⟩
    have h0 : min (ε / 2) (δ / 2) ≤ 0 := by
      rcases hbad with h | h
      · exact le_trans (min_le_left _ _) (by linarith)
      · rw [h]; exact le_trans (min_le_right _ _) (by norm_num)
    exact h0.trans (le_min measureReal_nonneg measureReal_nonneg)
  push Not at hbad
  obtain ⟨hε0, hδ0⟩ := hbad
  have hδpos : 0 < δ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hδ0)
  -- Union bound: the deviation event is covered by the two tails at distance ε.
  have hunion : δ ≤ μ.real {ω | p ω ≤ m - ε} + μ.real {ω | m + ε ≤ p ω} := by
    have hsub : {ω | ε ≤ |p ω - m|} ⊆ {ω | p ω ≤ m - ε} ∪ {ω | m + ε ≤ p ω} := by
      intro ω hω
      have hω' : ε ≤ |p ω - m| := hω
      rcases le_abs.mp hω' with h | h
      · exact Set.mem_union_right _ (by show m + ε ≤ p ω; linarith)
      · exact Set.mem_union_left _ (by show p ω ≤ m - ε; linarith)
    calc δ ≤ μ.real ({ω | p ω ≤ m - ε} ∪ {ω | m + ε ≤ p ω}) :=
          measureReal_mono hsub
      _ ≤ μ.real {ω | p ω ≤ m - ε} + μ.real {ω | m + ε ≤ p ω} :=
          measureReal_union_le _ _
  by_cases hleft : δ / 2 ≤ μ.real {ω | p ω ≤ m - ε}
  · -- Left tail heavy: thresholds (m - ε, m - ε/2).
    refine ⟨m - ε, m - ε / 2, by ring, le_min ?_ ?_⟩
    · exact le_trans (min_le_right _ _) hleft
    · -- Mean bound forces Pr[p ≥ m - ε/2] ≥ ε/2.
      have hex : ∃ ω, p ω ≤ m - ε := by
        by_contra hall
        push Not at hall
        have hempty : {ω | p ω ≤ m - ε} = (∅ : Set Ω) := by
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          exact not_le.mpr (hall ω)
        rw [hempty, measureReal_empty] at hleft
        linarith
      obtain ⟨ω₀, hω₀⟩ := hex
      have hb0 : 0 ≤ m - ε / 2 := by linarith [(hp01 ω₀).1]
      have hs_meas : MeasurableSet {ω | m - ε / 2 ≤ p ω} := measurableSet_le measurable_const hp
      set δL : ℝ := μ.real {ω | m - ε / 2 ≤ p ω} with hδL
      have hpt : ∀ ω, p ω ≤ (m - ε / 2) +
          (1 - (m - ε / 2)) * {ω | m - ε / 2 ≤ p ω}.indicator (fun _ => (1 : ℝ)) ω := by
        intro ω
        by_cases hx : m - ε / 2 ≤ p ω
        · have hmem : ω ∈ {ω | m - ε / 2 ≤ p ω} := hx
          rw [Set.indicator_of_mem hmem]
          simp only [mul_one]
          linarith [(hp01 ω).2]
        · have hmem : ω ∉ {ω | m - ε / 2 ≤ p ω} := hx
          rw [Set.indicator_of_notMem hmem]
          simp only [mul_zero, add_zero]
          linarith [not_le.mp hx |>.le]
      have hmean : m ≤ (m - ε / 2) + (1 - (m - ε / 2)) * δL := by
        have hIntR : Integrable (fun ω ↦ (m - ε / 2) +
            (1 - (m - ε / 2)) * {ω | m - ε / 2 ≤ p ω}.indicator (fun _ => (1 : ℝ)) ω) μ :=
          (integrable_const _).add ((hIndInt _ hs_meas).const_mul _)
        have hle := integral_mono_ae hInt hIntR (Filter.Eventually.of_forall hpt)
        rw [integral_add (integrable_const _) ((hIndInt _ hs_meas).const_mul _),
          integral_const_mul, integral_indicator_one μ hs_meas,
          integral_const, probReal_univ, smul_eq_mul, one_mul, ← hm] at hle
        exact hle
      have hδL_ge : ε / 2 ≤ δL := by
        have hδL0 : 0 ≤ δL := measureReal_nonneg
        have hcoef : (1 - (m - ε / 2)) * δL ≤ δL := by
          have h1 : 1 - (m - ε / 2) ≤ 1 := by linarith
          calc (1 - (m - ε / 2)) * δL ≤ 1 * δL :=
                mul_le_mul_of_nonneg_right h1 hδL0
            _ = δL := one_mul _
        linarith
      exact le_trans (min_le_left _ _) hδL_ge
  · -- Right tail heavy: thresholds (m + ε/2, m + ε).
    have hright : δ / 2 ≤ μ.real {ω | m + ε ≤ p ω} := by linarith
    refine ⟨m + ε / 2, m + ε, by ring, le_min ?_ ?_⟩
    · have hex : ∃ ω, m + ε ≤ p ω := by
        by_contra hall
        push Not at hall
        have hempty : {ω | m + ε ≤ p ω} = (∅ : Set Ω) := by
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          exact not_le.mpr (hall ω)
        rw [hempty, measureReal_empty] at hright
        linarith
      obtain ⟨ω₀, hω₀⟩ := hex
      have ha1 : m + ε / 2 ≤ 1 := by linarith [(hp01 ω₀).2]
      have hs_meas : MeasurableSet {ω | p ω ≤ m + ε / 2} := measurableSet_le hp measurable_const
      set δS : ℝ := μ.real {ω | p ω ≤ m + ε / 2} with hδS
      have hpt : ∀ ω, (m + ε / 2) - (m + ε / 2) * {ω | p ω ≤ m + ε / 2}.indicator (fun _ => (1 : ℝ)) ω
          ≤ p ω := by
        intro ω
        by_cases hx : p ω ≤ m + ε / 2
        · have hmem : ω ∈ {ω | p ω ≤ m + ε / 2} := hx
          rw [Set.indicator_of_mem hmem]
          simp only [mul_one, sub_self]
          exact (hp01 ω).1
        · have hmem : ω ∉ {ω | p ω ≤ m + ε / 2} := hx
          rw [Set.indicator_of_notMem hmem]
          simp only [mul_zero, sub_zero]
          linarith [not_le.mp hx |>.le]
      have hmean : (m + ε / 2) - (m + ε / 2) * δS ≤ m := by
        have hIntL : Integrable (fun ω ↦ (m + ε / 2) -
            (m + ε / 2) * {ω | p ω ≤ m + ε / 2}.indicator (fun _ => (1 : ℝ)) ω) μ :=
          (integrable_const _).sub ((hIndInt _ hs_meas).const_mul _)
        have hle := integral_mono_ae hIntL hInt (Filter.Eventually.of_forall hpt)
        rw [integral_sub (integrable_const _) ((hIndInt _ hs_meas).const_mul _),
          integral_const_mul, integral_indicator_one μ hs_meas,
          integral_const, probReal_univ, smul_eq_mul, one_mul, ← hm] at hle
        exact hle
      have hδS_ge : ε / 2 ≤ δS := by
        have hδS0 : 0 ≤ δS := measureReal_nonneg
        have hcoef : (m + ε / 2) * δS ≤ δS := by
          calc (m + ε / 2) * δS ≤ 1 * δS := mul_le_mul_of_nonneg_right ha1 hδS0
            _ = δS := one_mul _
        linarith
      exact le_trans (min_le_left _ _) hδS_ge
    · exact le_trans (min_le_right _ _) hright

end QSpeedupDepth

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (p : Ω → ℝ) (hp : Measurable p) (hp01 : ∀ ω, 0 ≤ p ω ∧ p ω ≤ 1) (ε : ℝ) :
    ∃ a b : ℝ, b - a = ε / 2 ∧
      min (ε / 2) (μ.real {ω | ε ≤ |p ω - ∫ ω', p ω' ∂μ|} / 2) ≤
        min (μ.real {ω | p ω ≤ a}) (μ.real {ω | b ≤ p ω}) :=
  QSpeedupDepth.proposition_8_2_proved μ p hp hp01 ε

#print axioms solution
