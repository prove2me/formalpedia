-- Prove2me | solution 1 for FoundationsML.MultiClass.pruning_node_reach_empirical_halving_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:42:43.870132+00:00
-- url     : https://prove2.me/submissions/ad484e40-3a33-4a1a-8a48-b5416c6514e4

import Mathlib
import Theorems.hex_3e.hex_75.Thm_FoundationsML_MultiClass_relative_chernoff_lower_tail

open MeasureTheory ProbabilityTheory Finset

theorem solution {Ω 𝒵 ι : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (hm : 0 < m) (Z : Fin m → Ω → 𝒵)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P) (D : Measure 𝒵)
    (hD : ∀ i, P.map (Z i) = D)
    (V : Finset ι) (reach : ι → Set 𝒵) (hreach : ∀ v, MeasurableSet (reach v))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P {ω | ∃ v ∈ V, 12 * Real.log (V.card / δ) / m < D.real (reach v) ∧
        2 * ((∑ i, (reach v).indicator (fun _ => (1 : ℝ)) (Z i ω)) / m) ≤ D.real (reach v)} ≤
      ENNReal.ofReal δ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases V.eq_empty_or_nonempty with hV | hV
  · subst hV; simp
  have ht : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
  set t : ℝ := (V.card : ℝ) with htdef
  set L := Real.log (t / δ) with hLdef
  have hL : 0 ≤ L := Real.log_nonneg (by
    rw [le_div_iff₀ hδ0]; have : (1 : ℝ) ≤ t := by rw [htdef]; exact Nat.one_le_cast.mpr hV.card_pos
    linarith)
  have hnode : ∀ v, P {ω | 12 * L / m < D.real (reach v) ∧
      2 * ((∑ i, (reach v).indicator (fun _ => (1 : ℝ)) (Z i ω)) / m) ≤ D.real (reach v)} ≤
      ENNReal.ofReal (δ / t) := by
    intro v
    set p := D.real (reach v)
    by_cases hpv : 12 * L / m < p
    swap
    · have : {ω | 12 * L / m < p ∧
          2 * ((∑ i, (reach v).indicator (fun _ => (1 : ℝ)) (Z i ω)) / m) ≤ p} = ∅ := by
        ext ω; simp [hpv]
      rw [this, measure_empty]; exact bot_le
    set f : 𝒵 → ℝ := (reach v).indicator (fun _ => (1 : ℝ)) with hf
    have hfm : Measurable f := measurable_const.indicator (hreach v)
    set X : Fin m → Ω → ℝ := fun i ω => f (Z i ω) with hX
    have hXm : ∀ i, Measurable (X i) := fun i => hfm.comp (hZ i)
    have hXind : iIndepFun X P := hind.comp (fun _ => f) (fun _ => hfm)
    have hX01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1 := by
      intro i ω; simp only [hX, hf, Set.mem_Icc]
      by_cases h : Z i ω ∈ reach v <;> simp [Set.indicator, h]
    have hXp : ∀ i, ∫ ω, X i ω ∂P = p := by
      intro i
      have : ∫ ω, f (Z i ω) ∂P = ∫ z, f z ∂(P.map (Z i)) :=
        (integral_map (hZ i).aemeasurable hfm.aestronglyMeasurable).symm
      simp only [hX]; rw [this, hD i, hf]; exact integral_indicator_one (hreach v)
    have hT := FoundationsML.MultiClass.relative_chernoff_lower_tail P m X hXm hXind hX01 p hXp
      (1 / 2) (by norm_num) (by norm_num)
    have hsub : {ω | 12 * L / m < p ∧
        2 * ((∑ i, (reach v).indicator (fun _ => (1 : ℝ)) (Z i ω)) / m) ≤ p} ⊆
        {ω | ∑ i, X i ω ≤ (1 - 1 / 2) * p * m} := by
      intro ω ⟨_, h2⟩
      simp only [Set.mem_ofPred_eq]
      have e : ∑ i, X i ω = ∑ i, (reach v).indicator (fun _ => (1 : ℝ)) (Z i ω) := rfl
      rw [e]
      set k := ∑ i, (reach v).indicator (fun _ => (1 : ℝ)) (Z i ω)
      have : 2 * k ≤ p * m := by
        have := mul_le_mul_of_nonneg_right h2 hm'.le
        rwa [show 2 * (k / m) * m = 2 * k by field_simp] at this
      linarith
    -- exponent comparison: `m p / 8 ≥ (3/2) L ≥ L`
    have hexp : Real.exp (-(m * p * (1 / 2) ^ 2) / 2) ≤ δ / t := by
      have h1 : 12 * L < p * m := by rwa [div_lt_iff₀ hm'] at hpv
      have h2 : -(m * p * (1 / 2 : ℝ) ^ 2) / 2 ≤ -L := by nlinarith
      calc Real.exp (-(m * p * (1 / 2) ^ 2) / 2) ≤ Real.exp (-L) := Real.exp_le_exp.2 h2
        _ = δ / t := by
          rw [hLdef, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    calc _ ≤ P {ω | ∑ i, X i ω ≤ (1 - 1 / 2) * p * m} := measure_mono hsub
      _ = ENNReal.ofReal (P.real _) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (δ / t) := ENNReal.ofReal_le_ofReal (hT.trans hexp)
  have hU : {ω | ∃ v ∈ V, 12 * L / m < D.real (reach v) ∧
        2 * ((∑ i, (reach v).indicator (fun _ => (1 : ℝ)) (Z i ω)) / m) ≤ D.real (reach v)} =
      ⋃ v ∈ V, {ω | 12 * L / m < D.real (reach v) ∧
        2 * ((∑ i, (reach v).indicator (fun _ => (1 : ℝ)) (Z i ω)) / m) ≤ D.real (reach v)} := by
    ext; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [hU]
  calc _ ≤ ∑ v ∈ V, P {ω | 12 * L / m < D.real (reach v) ∧
        2 * ((∑ i, (reach v).indicator (fun _ => (1 : ℝ)) (Z i ω)) / m) ≤ D.real (reach v)} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ V, ENNReal.ofReal (δ / t) := sum_le_sum fun v _ => hnode v
    _ = ENNReal.ofReal δ := by
      rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [← htdef]; field_simp
