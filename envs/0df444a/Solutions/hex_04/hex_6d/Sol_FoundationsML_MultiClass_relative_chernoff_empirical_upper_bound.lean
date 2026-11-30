-- Prove2me | solution 1 for FoundationsML.MultiClass.relative_chernoff_empirical_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:39:53.582588+00:00
-- url     : https://prove2.me/submissions/696b9377-8ca2-4234-9e01-c33f86bcba60

import Mathlib
import Theorems.hex_3e.hex_75.Thm_FoundationsML_MultiClass_relative_chernoff_lower_tail
import Theorems.hex_92.hex_65.Thm_FoundationsML_MultiClass_relative_chernoff_empirical_inversion

open MeasureTheory ProbabilityTheory Finset

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (hm : 0 < m) (X : Fin m → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hX01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (p : ℝ)
    (hp : ∀ i, ∫ ω, X i ω ∂P = p) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 / (m : ℝ)) * ∑ i, X i ω +
        Real.sqrt (2 * ((1 / (m : ℝ)) * ∑ i, X i ω) * Real.log (1 / δ) / m) +
        2 * Real.log (1 / δ) / m < p} ≤ δ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set L := Real.log (1 / δ) with hLdef
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hp0 : 0 ≤ p := by
    rw [← hp ⟨0, hm⟩]
    exact integral_nonneg fun ω => (hX01 _ ω).1
  set E := {ω | (1 / (m : ℝ)) * ∑ i, X i ω +
        Real.sqrt (2 * ((1 / (m : ℝ)) * ∑ i, X i ω) * L / m) + 2 * L / m < p} with hE
  have hph0 : ∀ ω, 0 ≤ (1 / (m : ℝ)) * ∑ i, X i ω := fun ω =>
    mul_nonneg (by positivity) (sum_nonneg fun i _ => (hX01 i ω).1)
  rcases hp0.eq_or_lt with hpz | hppos
  · -- `p = 0`: the event is empty
    have : E = ∅ := by
      ext ω
      simp only [hE, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt, ← hpz]
      have := hph0 ω
      have : 0 ≤ Real.sqrt (2 * ((1 / (m : ℝ)) * ∑ i, X i ω) * L / m) := Real.sqrt_nonneg _
      have : 0 ≤ 2 * L / m := by positivity
      linarith
    rw [this, measureReal_empty]; exact hδ0.le
  set γ := Real.sqrt (2 * L / (p * m)) with hγ
  have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
  have hγp : γ * p = Real.sqrt (2 * p * L / m) := by
    have e : 2 * p * L / m = p ^ 2 * (2 * L / (p * m)) := by field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp0, hγ, mul_comm]
  -- on the event, the sum falls below `(1 - γ) p m`
  have hsub : ∀ ω ∈ E, ∑ i, X i ω < (1 - γ) * p * m := by
    intro ω hω
    by_contra hcon
    push Not at hcon
    set ph := (1 / (m : ℝ)) * ∑ i, X i ω with hph
    have h1 : p - ph ≤ Real.sqrt (2 * p * L / m) := by
      rw [← hγp, hph]
      have : (1 - γ) * p ≤ (1 / (m : ℝ)) * ∑ i, X i ω := by
        have h' := mul_le_mul_of_nonneg_left hcon (show 0 ≤ 1 / (m : ℝ) by positivity)
        have e : 1 / (m : ℝ) * ((1 - γ) * p * m) = (1 - γ) * p := by field_simp
        linarith
      linarith
    have h2 := (FoundationsML.MultiClass.relative_chernoff_empirical_inversion p ph L m hm'
      hp0 (hph0 ω) hL h1).2.1
    simp only [hE, Set.mem_setOf_eq] at hω
    linarith
  by_cases hγ1 : γ ≤ 1
  · have hT := FoundationsML.MultiClass.relative_chernoff_lower_tail P m X hX hind hX01 p hp γ
      hγ0 hγ1
    have hexp : Real.exp (-(m * p * γ ^ 2) / 2) = δ := by
      have : (m : ℝ) * p * γ ^ 2 = 2 * L := by
        rw [hγ, Real.sq_sqrt (by positivity)]; field_simp
      rw [this, show -(2 * L) / 2 = -L by ring, hLdef, Real.exp_neg,
        Real.exp_log (by positivity)]
      field_simp
    rw [hexp] at hT
    calc P.real E ≤ P.real {ω | ∑ i, X i ω ≤ (1 - γ) * p * m} :=
          measureReal_mono (fun ω hω => (hsub ω hω).le) (measure_ne_top _ _)
      _ ≤ δ := hT
  · push Not at hγ1
    have : E = ∅ := by
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hω
      have h := hsub ω hω
      have h0 : 0 ≤ ∑ i, X i ω := sum_nonneg fun i _ => (hX01 i ω).1
      have : (1 - γ) * p * m < 0 := by
        have : (1 - γ) * p < 0 := mul_neg_of_neg_of_pos (by linarith) hppos
        nlinarith
      linarith
    rw [this, measureReal_empty]; exact hδ0.le
