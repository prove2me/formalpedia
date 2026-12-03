-- Prove2me | solution 1 for SambaPG.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:13:13.934887+00:00
-- url     : https://prove2.me/submissions/b9329b7d-53a6-4ded-9614-8d3722f3546a

import Mathlib
import Definitions.hex_42.hex_b1.Def_SambaPG_regret

open MeasureTheory ProbabilityTheory

theorem solution {A : Type*} [Fintype A] [DecidableEq A] (B : SambaPG.BernoulliBandit A)
    {Ω : Type*} [MΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : ℕ → Ω → A → ℝ) (hRm : ∀ t a, Measurable fun ω => R t ω a)
    (hR01 : ∀ t a, ∀ᵐ ω ∂μ, R t ω a = 0 ∨ R t ω a = 1)
    (hRmean : ∀ t a, μ {ω | R t ω a = 1} = ENNReal.ofReal (B.r a))
    (I : ℕ → Ω → A) (hIm : ∀ t a, MeasurableSet {ω | I t ω = a})
    (hind : ∀ t a, IndepFun ({ω | I t ω = a}.indicator (1 : Ω → ℝ)) (fun ω => R t ω a) μ)
    (H : ℕ → MeasurableSpace Ω) (hH : ∀ t, H t ≤ MΩ) (T : ℕ) :
    SambaPG.policyRegret B μ R I T =
      ∑ a ∈ Finset.univ.erase B.aStar, (B.rStar - B.r a) *
        ∫ ω, ∑ t ∈ Finset.range T, (μ[{ω' | I t ω' = a}.indicator (1 : Ω → ℝ) | H t]) ω ∂μ := by
  set ind : ℕ → A → Ω → ℝ := fun t a => {ω | I t ω = a}.indicator (1 : Ω → ℝ) with hind_def
  set p : ℕ → A → ℝ := fun t a => μ.real {ω | I t ω = a} with hp_def
  have hind_int : ∀ t a, Integrable (ind t a) μ := fun t a =>
    (integrable_const (1 : ℝ)).indicator (hIm t a)
  have hind_integral : ∀ t a, ∫ ω, ind t a ω ∂μ = p t a := fun t a =>
    integral_indicator_one (hIm t a)
  -- R_a(t) agrees a.e. with the indicator of {R_a(t) = 1}
  have hRae : ∀ t a, (fun ω => R t ω a) =ᵐ[μ] {ω | R t ω a = 1}.indicator (1 : Ω → ℝ) := by
    intro t a
    filter_upwards [hR01 t a] with ω h
    rcases h with h | h <;> simp [Set.indicator, h]
  have hRset : ∀ t a, MeasurableSet {ω | R t ω a = 1} := fun t a =>
    hRm t a (measurableSet_singleton 1)
  have hR_int : ∀ t a, Integrable (fun ω => R t ω a) μ := fun t a =>
    ((integrable_const (1 : ℝ)).indicator (hRset t a)).congr (hRae t a).symm
  have hR_integral : ∀ t a, ∫ ω, R t ω a ∂μ = B.r a := by
    intro t a
    rw [integral_congr_ae (hRae t a), integral_indicator_one (hRset t a), measureReal_def,
      hRmean, ENNReal.toReal_ofReal (B.r_mem a).1]
  have hprod : ∀ t a, ∫ ω, ind t a ω * R t ω a ∂μ = p t a * B.r a := by
    intro t a
    have h := (hind t a).integral_mul_eq_mul_integral (hind_int t a).aestronglyMeasurable
      (hR_int t a).aestronglyMeasurable
    rw [← hind_integral, ← hR_integral]
    exact h
  have hdecomp : ∀ t ω, R t ω (I t ω) = ∑ a, ind t a ω * R t ω a := by
    intro t ω
    rw [Finset.sum_eq_single (I t ω)]
    · simp [hind_def]
    · intro b _ hb
      simp [hind_def, Set.indicator, Ne.symm hb]
    · simp
  have hpsum : ∀ t, ∑ a, p t a = 1 := by
    intro t
    have h1 : ∀ ω, ∑ a, ind t a ω = 1 := by
      intro ω
      rw [Finset.sum_eq_single (I t ω)]
      · simp [hind_def]
      · intro b _ hb
        simp [hind_def, Set.indicator, Ne.symm hb]
      · simp
    have := integral_finset_sum (μ := μ) Finset.univ (fun a _ => hind_int t a)
    simp only [h1, integral_const, probReal_univ, smul_eq_mul, one_mul] at this
    simp only [← hind_integral]
    exact this.symm
  have hbd : ∀ t a, ∀ᵐ ω ∂μ, ‖ind t a ω‖ ≤ 1 := fun t a =>
    Filter.Eventually.of_forall fun ω => by
      simp only [hind_def, Set.indicator]; split_ifs <;> simp
  have hLHS : ∫ ω, ∑ t ∈ Finset.range T, R t ω (I t ω) ∂μ
      = ∑ t ∈ Finset.range T, ∑ a, p t a * B.r a := by
    simp_rw [hdecomp]
    rw [integral_finset_sum _ (fun t _ => integrable_finset_sum _
      (fun a _ => (hR_int t a).bdd_mul (hind_int t a).aestronglyMeasurable (hbd t a)))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_finset_sum _ (fun a _ => (hR_int t a).bdd_mul
      (hind_int t a).aestronglyMeasurable (hbd t a))]
    exact Finset.sum_congr rfl fun a _ => hprod t a
  have hRHS : ∀ a, ∫ ω, ∑ t ∈ Finset.range T,
      (μ[{ω' | I t ω' = a}.indicator (1 : Ω → ℝ) | H t]) ω ∂μ = ∑ t ∈ Finset.range T, p t a := by
    intro a
    rw [integral_finset_sum _ (fun t _ => integrable_condExp)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_condExp (hH t)]
    exact hind_integral t a
  unfold SambaPG.policyRegret
  rw [hLHS]
  simp_rw [hRHS]
  have hstar : ∑ a ∈ Finset.univ.erase B.aStar, (B.rStar - B.r a) * ∑ t ∈ Finset.range T, p t a
      = ∑ a, (B.rStar - B.r a) * ∑ t ∈ Finset.range T, p t a := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ B.aStar)]
    simp [SambaPG.BernoulliBandit.rStar]
  rw [hstar]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  have : ∀ t ∈ Finset.range T, ∑ a, (B.rStar - B.r a) * p t a = B.rStar - ∑ a, p t a * B.r a := by
    intro t _
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hpsum, mul_one, mul_comm]
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
  simp [mul_comm]
