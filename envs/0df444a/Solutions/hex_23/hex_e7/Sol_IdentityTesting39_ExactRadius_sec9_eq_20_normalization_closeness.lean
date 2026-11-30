-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec9_eq_20_normalization_closeness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:59:39.52171+00:00
-- url     : https://prove2.me/submissions/a76703d6-585b-4dd2-b850-b4b114c1dc22

import Theorems.hex_13.hex_67.Thm_IdentityTesting39_ExactRadius_head_poisson_hellinger
import Theorems.hex_dd.hex_35.Thm_IdentityTesting39_ExactRadius_sec9_eq_18_19_normalization

open MeasureTheory ProbabilityTheory IdentityTesting39.ExactRadius
open scoped BigOperators ENNReal

namespace Sec9Help

lemma tv_abs_le {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {A : Set X} (hA : MeasurableSet A) :
    |(μ A).toReal - (ν A).toReal| ≤ MarkovChainCLT.tvDist μ ν := by
  apply le_csSup
  · refine ⟨(μ Set.univ).toReal + (ν Set.univ).toReal, ?_⟩
    rintro r ⟨B, -, rfl⟩
    have h1 : (μ B).toReal ≤ (μ Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    have h2 : (ν B).toReal ≤ (ν Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    have := ENNReal.toReal_nonneg (a := μ B)
    have := ENNReal.toReal_nonneg (a := ν B)
    rw [abs_le]; constructor <;> linarith
  · exact ⟨A, hA, rfl⟩

lemma tv_le_of {X : Type*} [MeasurableSpace X] (μ ν : Measure X) {c : ℝ}
    (h : ∀ A, MeasurableSet A → |(μ A).toReal - (ν A).toReal| ≤ c) :
    MarkovChainCLT.tvDist μ ν ≤ c := by
  refine csSup_le ⟨|(μ ∅).toReal - (ν ∅).toReal|, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro r ⟨A, hA, rfl⟩
  exact h A hA

lemma tv_triangle {X : Type*} [MeasurableSpace X] (μ ν ρ : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    MarkovChainCLT.tvDist μ ρ ≤ MarkovChainCLT.tvDist μ ν + MarkovChainCLT.tvDist ν ρ := by
  apply tv_le_of
  intro A hA
  calc |(μ A).toReal - (ρ A).toReal|
      ≤ |(μ A).toReal - (ν A).toReal| + |(ν A).toReal - (ρ A).toReal| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (tv_abs_le μ ν hA) (tv_abs_le ν ρ hA)

lemma measurable_poi_prod {ι : Type} [Fintype ι] (n : ℝ) (x : ι → ℕ) :
    Measurable (fun p : ι → ℝ => ∏ i, poissonMeasure (Real.toNNReal (n * p i)) {x i}) := by
  simp_rw [poissonMeasure_singleton]
  apply Finset.measurable_prod
  intro i _
  apply Measurable.ennreal_ofReal
  apply Measurable.div_const
  apply Measurable.mul
  · exact (measurable_neg.comp (measurable_coe_nnreal_real.comp
      (measurable_real_toNNReal.comp (by fun_prop : Measurable fun p : ι → ℝ => n * p i)))).exp
  · exact (measurable_coe_nnreal_real.comp
      (measurable_real_toNNReal.comp (by fun_prop : Measurable fun p : ι → ℝ => n * p i))).pow_const _

instance poiExp_prob {ι : Type} [Fintype ι] (n : ℝ) (p : ι → ℝ) :
    IsProbabilityMeasure (poissonExperiment n p) := by
  unfold poissonExperiment; infer_instance

/-- A Poisson mixture over a finite prior is the finite mixture of product Poisson laws. -/
lemma mix_eq {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℝ) (F : (ι → Bool) → ι → ℝ)
    (ρ : Measure (ι → Bool)) :
    poissonMixture n (ρ.map F) = ∑ s, ρ {s} • poissonExperiment n (F s) := by
  have hF : Measurable F := measurable_of_countable F
  rw [Measure.ext_iff_singleton]
  intro x
  rw [poissonMixture, Measure.sum_smul_dirac_singleton, lintegral_map (measurable_poi_prod n x) hF,
    lintegral_fintype, Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, poissonExperiment, Measure.pi_singleton, mul_comm]

lemma mix_finite {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℝ) (F : (ι → Bool) → ι → ℝ)
    (ρ : Measure (ι → Bool)) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (poissonMixture n (ρ.map F)) := by
  rw [mix_eq]
  constructor
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine ENNReal.sum_lt_top.2 fun s _ => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)

end Sec9Help

open Sec9Help in
theorem solution {ι : Type} [Fintype ι] (q : ι → ℝ) (ε : ℝ)
    (ℓ u π : ι → ℝ) (n : ℝ) (hq : ProbabilityVector q) (hprep : PreparedLaws q ε ℓ u π)
    (hε : 0 < ε) (hn : 0 ≤ n) :
    MarkovChainCLT.tvDist
      (poissonMixture n (Measure.map (fun s => deficitNormalization q ε (twoPointDraw ℓ u s))
        (bernoulliProduct π)))
      (poissonMixture n (Measure.map (twoPointDraw ℓ u) (bernoulliProduct π))) ≤
    (bernoulliProduct π {s | ¬ GoodNormalization q ε (twoPointDraw ℓ u s)}).toReal +
      2 * Real.sqrt (2 * n * (∫ s, (∑ i, twoPointDraw ℓ u s i - 1)^2 ∂bernoulliProduct π) / ε) := by
  classical
  have hpi0 : ∀ i, 0 ≤ π i := fun i => by have := (hprep.1 i).2.2.2.1; linarith
  have hpi1 : ∀ i, π i ≤ 1 := fun i => (hprep.1 i).2.2.2.2.1
  have hρ : IsProbabilityMeasure (bernoulliProduct π) := by
    unfold bernoulliProduct
    haveI : ∀ i, IsProbabilityMeasure (ENNReal.ofReal (π i) • Measure.dirac true +
        ENNReal.ofReal (1 - π i) • Measure.dirac false) := fun i => by
      constructor
      simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (hpi0 i) (by linarith [hpi1 i])]; simp
    infer_instance
  set ρ := bernoulliProduct π with hρdef
  set F : (ι → Bool) → ι → ℝ := fun s => deficitNormalization q ε (twoPointDraw ℓ u s)
  set U : (ι → Bool) → ι → ℝ := twoPointDraw ℓ u
  set Z : (ι → Bool) → ℝ := fun s => ∑ i, U s i
  set c := Real.sqrt (2 * n / ε)
  have hU0 : ∀ s i, 0 ≤ U s i := by
    intro s i; simp only [U, twoPointDraw]
    obtain ⟨h1, h2, h3, -⟩ := hprep.1 i
    split_ifs <;> linarith
  -- per-draw bound
  have hper : ∀ s (A : Set (ι → ℕ)), MeasurableSet A →
      |(poissonExperiment n (F s) A).toReal - (poissonExperiment n (U s) A).toReal| ≤
        (if GoodNormalization q ε (U s) then 0 else 1) + c * |Z s - 1| := by
    intro s A hA
    have hc0 : 0 ≤ c * |Z s - 1| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    by_cases hG : GoodNormalization q ε (U s)
    · rw [if_pos hG, zero_add]
      refine (tv_abs_le _ _ hA).trans ((head_poisson_hellinger n hn (F s) (U s)).trans ?_)
      have h1819 := ((sec9_eq_18_19_normalization q (U s) ε hq hε (hU0 s)).2 hG).2
      calc Real.sqrt (n * ∑ i, (Real.sqrt (F s i) - Real.sqrt (U s i))^2)
          ≤ Real.sqrt (n * (2 * (Z s - 1)^2 / ε)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1819 hn)
        _ = c * |Z s - 1| := by
            rw [show n * (2 * (Z s - 1)^2 / ε) = (2 * n / ε) * (Z s - 1)^2 by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
    · rw [if_neg hG]
      have h1 : (poissonExperiment n (F s) A).toReal ≤ 1 := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      have h2 : (poissonExperiment n (U s) A).toReal ≤ 1 := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      have := ENNReal.toReal_nonneg (a := poissonExperiment n (F s) A)
      have := ENNReal.toReal_nonneg (a := poissonExperiment n (U s) A)
      rw [abs_le]; constructor <;> linarith
  -- the mixture bound
  have hmixA : ∀ (G : (ι → Bool) → ι → ℝ) (A : Set (ι → ℕ)),
      (poissonMixture n (ρ.map G) A).toReal = ∑ s, ρ.real {s} * (poissonExperiment n (G s) A).toReal := by
    intro G A
    rw [mix_eq, Measure.coe_finsetSum, Finset.sum_apply, ENNReal.toReal_sum
      (fun s _ => by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, measureReal_def]
  have hw0 : ∀ s, 0 ≤ ρ.real {s} := fun s => measureReal_nonneg
  have hw1 : ∑ s, ρ.real {s} = 1 := by
    rw [sum_measureReal_singleton (μ := ρ) Finset.univ, Finset.coe_univ, probReal_univ]
  have hGc : ∑ s, ρ.real {s} * (if GoodNormalization q ε (U s) then 0 else 1) =
      (ρ {s | ¬ GoodNormalization q ε (U s)}).toReal := by
    have e : ∀ s, ρ.real {s} * (if GoodNormalization q ε (U s) then 0 else 1) =
        if ¬ GoodNormalization q ε (U s) then ρ.real {s} else 0 := by
      intro s; split_ifs <;> simp_all
    simp_rw [e]
    rw [← Finset.sum_filter, sum_measureReal_singleton, measureReal_def]
    congr 2; ext s; simp
  have hCS : ∑ s, ρ.real {s} * |Z s - 1| ≤ Real.sqrt (∫ s, (Z s - 1)^2 ∂ρ) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun s => Real.sqrt (ρ.real {s}))
      (fun s => Real.sqrt (ρ.real {s}) * |Z s - 1|)
    have e1 : ∀ s, Real.sqrt (ρ.real {s}) * (Real.sqrt (ρ.real {s}) * |Z s - 1|) =
        ρ.real {s} * |Z s - 1| := fun s => by
      rw [← mul_assoc, Real.mul_self_sqrt (hw0 s)]
    have e2 : ∀ s, Real.sqrt (ρ.real {s}) ^ 2 = ρ.real {s} := fun s => Real.sq_sqrt (hw0 s)
    have e3 : ∀ s, (Real.sqrt (ρ.real {s}) * |Z s - 1|)^2 = ρ.real {s} * (Z s - 1)^2 := fun s => by
      rw [mul_pow, e2, sq_abs]
    simp_rw [e1, e2, e3, hw1, Real.sqrt_one, one_mul] at h
    rw [integral_fintype]
    · simpa [smul_eq_mul] using h
    · exact Integrable.of_finite
  apply tv_le_of
  intro A hA
  rw [hmixA F A, hmixA U A, ← Finset.sum_sub_distrib]
  calc |∑ s, (ρ.real {s} * (poissonExperiment n (F s) A).toReal -
          ρ.real {s} * (poissonExperiment n (U s) A).toReal)|
      ≤ ∑ s, |ρ.real {s} * (poissonExperiment n (F s) A).toReal -
          ρ.real {s} * (poissonExperiment n (U s) A).toReal| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, ρ.real {s} * ((if GoodNormalization q ε (U s) then 0 else 1) + c * |Z s - 1|) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 s)]
        exact mul_le_mul_of_nonneg_left (hper s A hA) (hw0 s)
    _ = (ρ {s | ¬ GoodNormalization q ε (U s)}).toReal + c * ∑ s, ρ.real {s} * |Z s - 1| := by
        simp_rw [mul_add, Finset.sum_add_distrib, hGc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ (ρ {s | ¬ GoodNormalization q ε (U s)}).toReal + c * Real.sqrt (∫ s, (Z s - 1)^2 ∂ρ) := by
        gcongr
    _ ≤ _ := by
        suffices h : c * Real.sqrt (∫ s, (Z s - 1)^2 ∂ρ) ≤
            2 * Real.sqrt (2 * n * (∫ s, (Z s - 1)^2 ∂ρ) / ε) by linarith
        rw [← Real.sqrt_mul (by positivity)]
        have e : 2 * n / ε * ∫ s, (Z s - 1)^2 ∂ρ = 2 * n * (∫ s, (Z s - 1)^2 ∂ρ) / ε := by ring
        rw [e]
        have := Real.sqrt_nonneg (2 * n * (∫ s, (Z s - 1)^2 ∂ρ) / ε)
        linarith
