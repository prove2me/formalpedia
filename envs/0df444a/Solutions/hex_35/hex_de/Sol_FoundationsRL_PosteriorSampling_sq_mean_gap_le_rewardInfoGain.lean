-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.sq_mean_gap_le_rewardInfoGain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:29:09.985059+00:00
-- url     : https://prove2.me/submissions/cd6e96aa-213e-44be-977d-a0acffbbbeff

import Theorems.hex_6a.hex_c0.Thm_FoundationsRL_PosteriorSampling_roundLaw_select_posterior
import Theorems.hex_9c.hex_1e.Thm_FoundationsRL_PosteriorSampling_select_eq_optPosterior
import Theorems.hex_82.hex_aa.Thm_FoundationsRL_PosteriorSampling_roundLaw_reward
import Theorems.hex_f1.hex_8d.Thm_BanditAlgorithm_pinsker_squared_bounded_expectation_difference
import Definitions.hex_67.hex_a5.Def_FoundationsRL_PosteriorSampling_infoGain

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory FoundationsRL.PosteriorSampling
open scoped ENNReal

namespace GPinsk

variable {A : ℕ}

lemma measPhi : Measurable (fun z : RoundOutcome A => (z.1, z.2.2)) :=
  measurable_fst.prodMk (measurable_snd.comp measurable_snd)

lemma measSet (a : Fin A) {S : Set (Fin A × (Fin A → ℝ))} (hS : MeasurableSet S) :
    MeasurableSet {z : RoundOutcome A | z.1 = a ∧ z.2.2 ∈ S} := by
  have : {z : RoundOutcome A | z.1 = a ∧ z.2.2 ∈ S} =
      (fun z : RoundOutcome A => (z.1, z.2.2)) ⁻¹' ({a} ×ˢ S) := by
    ext z; simp
  rw [this]; exact measPhi ((measurableSet_singleton a).prod hS)

lemma measS (a' : Fin A) : MeasurableSet {w : Fin A × (Fin A → ℝ) | w.1 = a'} :=
  measurable_fst (measurableSet_singleton a')

lemma map_set (ρ : Measure (RoundOutcome A)) (κ : Measure (Fin A))
    (ν : Measure (Fin A × (Fin A → ℝ))) [SFinite κ] [SFinite ν]
    (h1 : ρ.map (fun z : RoundOutcome A => (z.1, z.2.2)) = κ.prod ν)
    (a : Fin A) {S : Set (Fin A × (Fin A → ℝ))} (hS : MeasurableSet S) :
    ρ {z : RoundOutcome A | z.1 = a ∧ z.2.2 ∈ S} = κ {a} * ν S := by
  have : {z : RoundOutcome A | z.1 = a ∧ z.2.2 ∈ S} =
      (fun z : RoundOutcome A => (z.1, z.2.2)) ⁻¹' ({a} ×ˢ S) := by
    ext z; simp
  rw [this, ← Measure.map_apply measPhi ((measurableSet_singleton a).prod hS), h1,
    Measure.prod_prod]

lemma int_set (ρ : Measure (RoundOutcome A)) (κ : Measure (Fin A))
    (ν : Measure (Fin A × (Fin A → ℝ))) [SFinite κ] [SFinite ν]
    (h1 : ρ.map (fun z : RoundOutcome A => (z.1, z.2.2)) = κ.prod ν)
    (a b : Fin A) {S : Set (Fin A × (Fin A → ℝ))} (hS : MeasurableSet S) :
    ∫ z in {z : RoundOutcome A | z.1 = a ∧ z.2.2 ∈ S}, z.2.2.2 b ∂ρ =
      κ.real {a} * ∫ w in S, w.2 b ∂ν := by
  have : {z : RoundOutcome A | z.1 = a ∧ z.2.2 ∈ S} =
      (fun z : RoundOutcome A => (z.1, z.2.2)) ⁻¹' ({a} ×ˢ S) := by
    ext z; simp
  rw [this]
  have hf : AEStronglyMeasurable (fun w : Fin A × (Fin A × (Fin A → ℝ)) => w.2.2 b)
      (ρ.map (fun z : RoundOutcome A => (z.1, z.2.2))) :=
    ((measurable_pi_apply b).comp (measurable_snd.comp measurable_snd)).aestronglyMeasurable
  have := setIntegral_map ((measurableSet_singleton a).prod hS) hf measPhi.aemeasurable
  simp only at this
  rw [← this, h1, ← Measure.prod_restrict, integral_fun_snd (fun y : Fin A × (Fin A → ℝ) => y.2 b)]
  simp [Measure.real]

lemma mean_cond (ν : Measure (Fin A × (Fin A → ℝ))) (S : Set (Fin A × (Fin A → ℝ))) (b : Fin A) :
    ∫ w, w.2 b ∂(cond ν S) = (ν S)⁻¹.toReal * ∫ w in S, w.2 b ∂ν := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]

lemma main (ρ : Measure (RoundOutcome A)) [IsProbabilityMeasure ρ]
    (κ : Measure (Fin A)) [IsProbabilityMeasure κ]
    (ν : Measure (Fin A × (Fin A → ℝ))) [IsProbabilityMeasure ν]
    (h1 : ρ.map (fun z : RoundOutcome A => (z.1, z.2.2)) = κ.prod ν)
    (h2 : κ = ν.map Prod.fst)
    (h3 : ρ {z | z.2.1 ∈ Set.Icc (0:ℝ) 1 ∧ ∀ a, z.2.2.2 a ∈ Set.Icc (0:ℝ) 1} = 1)
    (h4 : ∀ a a' : Fin A, ∫ z in {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}, z.2.1 ∂ρ =
        ∫ z in {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}, z.2.2.2 a ∂ρ) :
    ENNReal.ofReal (∑ a, ∑ a', (κ {a}).toReal * (κ {a'}).toReal *
      ((∫ w, w.2 a ∂(cond ν {w | w.1 = a'})) - ∫ w, w.2 a ∂ν) ^ 2) ≤
    ∫⁻ z, klDiv ((cond ρ {z' : RoundOutcome A | z'.1 = z.1 ∧ z'.2.2.1 = z.2.2.1}).map
        (fun z => z.2.1))
      ((cond ρ {z' : RoundOutcome A | z'.1 = z.1}).map (fun z => z.2.1)) ∂ρ := by
  classical
  have hr : Measurable (fun z : RoundOutcome A => z.2.1) := measurable_fst.comp measurable_snd
  have hE : ∀ a a', {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'} =
      {z | z.1 = a ∧ z.2.2 ∈ {w : Fin A × (Fin A → ℝ) | w.1 = a'}} := fun a a' => rfl
  have hEa : ∀ a, {z : RoundOutcome A | z.1 = a} =
      {z | z.1 = a ∧ z.2.2 ∈ (Set.univ : Set (Fin A × (Fin A → ℝ)))} := by
    intro a; ext z; simp
  have hκS : ∀ a', κ {a'} = ν {w : Fin A × (Fin A → ℝ) | w.1 = a'} := by
    intro a'; rw [h2, Measure.map_apply measurable_fst (measurableSet_singleton a')]; rfl
  have hρE : ∀ a a', ρ {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'} = κ {a} * κ {a'} := by
    intro a a'; rw [hE, map_set ρ κ ν h1 a (measS a'), ← hκS a']
  have hρEa : ∀ a, ρ {z : RoundOutcome A | z.1 = a} = κ {a} := by
    intro a; rw [hEa, map_set ρ κ ν h1 a MeasurableSet.univ, measure_univ, mul_one]
  have hEm : ∀ a a', MeasurableSet {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'} := by
    intro a a'; rw [hE]; exact measSet a (measS a')
  have hEam : ∀ a, MeasurableSet {z : RoundOutcome A | z.1 = a} :=
    fun a => measurable_fst (measurableSet_singleton a)
  set Sup := {z : RoundOutcome A | z.2.1 ∈ Set.Icc (0:ℝ) 1 ∧ ∀ a, z.2.2.2 a ∈ Set.Icc (0:ℝ) 1}
    with hSup
  have hSupM : MeasurableSet Sup := by
    have : Sup = (fun z : RoundOutcome A => z.2.1) ⁻¹' Set.Icc 0 1 ∩
        ⋂ a, (fun z : RoundOutcome A => z.2.2.2 a) ⁻¹' Set.Icc 0 1 := by
      ext z; simp [Sup]
    rw [this]
    exact ((measurable_fst.comp measurable_snd) measurableSet_Icc).inter
      (MeasurableSet.iInter fun a => (((measurable_pi_apply a).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))) measurableSet_Icc))
  have hae : ∀ᵐ z ∂ρ, z ∈ Sup := mem_ae_iff.mpr ((prob_compl_eq_zero_iff hSupM).mpr h3)
  have hrInt : Integrable (fun z : RoundOutcome A => z.2.1) ρ := by
    refine Integrable.of_bound (measurable_fst.comp measurable_snd).aestronglyMeasurable 1 ?_
    filter_upwards [hae] with z hz
    obtain ⟨h0, h1⟩ := hz.1
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hfInt : ∀ b, Integrable (fun z : RoundOutcome A => z.2.2.2 b) ρ := by
    intro b
    refine Integrable.of_bound ((measurable_pi_apply b).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))).aestronglyMeasurable 1 ?_
    filter_upwards [hae] with z hz
    obtain ⟨h0, h1⟩ := hz.2 b
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hpart : ∀ (g : RoundOutcome A → ℝ), Integrable g ρ → ∀ a,
      ∫ z in {z : RoundOutcome A | z.1 = a}, g z ∂ρ =
        ∑ a', ∫ z in {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}, g z ∂ρ := by
    intro g hg a
    have : {z : RoundOutcome A | z.1 = a} =
        ⋃ a', {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'} := by
      ext z; simp
    rw [this, integral_iUnion_fintype]
    · intro a'; exact hEm a a'
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro z hz hz'
      exact hij (hz.2.symm.trans hz'.2)
    · intro a'; exact hg.integrableOn
  set f : ℝ → ℝ := fun x => max 0 (min x 1) with hfdef
  have hfm : Measurable f := measurable_const.max (measurable_id.min measurable_const)
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_max_left _ _
  have hf1 : ∀ x, f x ≤ 1 := fun x => max_le zero_le_one (min_le_right _ _)
  have hfclamp : ∀ s : Set (RoundOutcome A), MeasurableSet s →
      ∫ z in s, f z.2.1 ∂ρ = ∫ z in s, z.2.1 ∂ρ := by
    intro s hs
    refine setIntegral_congr_ae hs ?_
    filter_upwards [hae] with z hz _
    obtain ⟨h0, h1⟩ := hz.1
    simp [f, min_eq_left h1, max_eq_right h0]
  have hmeanmap : ∀ s : Set (RoundOutcome A),
      ∫ x, f x ∂((cond ρ s).map (fun z : RoundOutcome A => z.2.1)) =
        (ρ s)⁻¹.toReal * ∫ z in s, f z.2.1 ∂ρ := by
    intro s
    rw [integral_map hr.aemeasurable hfm.aestronglyMeasurable,
      ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  have hterm : ∀ a a', ENNReal.ofReal ((κ {a}).toReal * (κ {a'}).toReal *
      ((∫ w, w.2 a ∂(cond ν {w : Fin A × (Fin A → ℝ) | w.1 = a'})) - ∫ w, w.2 a ∂ν) ^ 2) ≤
      ρ {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'} *
        klDiv ((cond ρ {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}).map (fun z => z.2.1))
          ((cond ρ {z : RoundOutcome A | z.1 = a}).map (fun z => z.2.1)) := by
    intro a a'
    by_cases hk : κ {a} = 0 ∨ κ {a'} = 0
    · rcases hk with hk | hk <;> simp [hk]
    have hka : κ {a} ≠ 0 := fun h => hk (Or.inl h)
    have hka' : κ {a'} ≠ 0 := fun h => hk (Or.inr h)
    have hne : ρ {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'} ≠ 0 := by
      rw [hρE]; exact mul_ne_zero hka hka'
    have hnea : ρ {z : RoundOutcome A | z.1 = a} ≠ 0 := by rw [hρEa]; exact hka
    have := cond_isProbabilityMeasure (μ := ρ) hne
    have := cond_isProbabilityMeasure (μ := ρ) hnea
    have : IsProbabilityMeasure ((cond ρ {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}).map
        (fun z => z.2.1)) :=
      Measure.isProbabilityMeasure_map hr.aemeasurable
    have : IsProbabilityMeasure ((cond ρ {z : RoundOutcome A | z.1 = a}).map
        (fun z => z.2.1)) :=
      Measure.isProbabilityMeasure_map hr.aemeasurable
    have hkapos : 0 < (κ {a}).toReal := ENNReal.toReal_pos hka (measure_ne_top _ _)
    have hka'pos : 0 < (κ {a'}).toReal := ENNReal.toReal_pos hka' (measure_ne_top _ _)
    have hP : ∫ x, f x ∂((cond ρ {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}).map
        (fun z => z.2.1)) = ∫ w, w.2 a ∂(cond ν {w : Fin A × (Fin A → ℝ) | w.1 = a'}) := by
      rw [hmeanmap, hfclamp _ (hEm a a'), h4, hρE, hE, int_set ρ κ ν h1 a a (measS a'),
        mean_cond, ← hκS]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_mul, Measure.real]
      field_simp
    have hQ : ∫ x, f x ∂((cond ρ {z : RoundOutcome A | z.1 = a}).map
        (fun z => z.2.1)) = ∫ w, w.2 a ∂ν := by
      rw [hmeanmap, hfclamp _ (hEam a), hpart _ hrInt]
      simp only [h4]
      rw [← hpart (fun z => z.2.2.2 a) (hfInt a), hρEa, hEa, int_set ρ κ ν h1 a a MeasurableSet.univ,
        Measure.restrict_univ]
      simp only [ENNReal.toReal_inv, Measure.real]
      field_simp
    by_cases hKL : klDiv ((cond ρ {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}).map
        (fun z => z.2.1)) ((cond ρ {z : RoundOutcome A | z.1 = a}).map (fun z => z.2.1)) = ⊤
    · rw [hKL, ENNReal.mul_top hne]; exact le_top
    have hpin := pinsker_squared_bounded_expectation_difference _ _ f hfm hf0 hf1 hKL
    rw [hP, hQ] at hpin
    have eqR : ρ {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'} *
        klDiv ((cond ρ {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}).map (fun z => z.2.1))
          ((cond ρ {z : RoundOutcome A | z.1 = a}).map (fun z => z.2.1)) =
        ENNReal.ofReal ((κ {a}).toReal * (κ {a'}).toReal *
          (klDiv ((cond ρ {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}).map (fun z => z.2.1))
          ((cond ρ {z : RoundOutcome A | z.1 = a}).map (fun z => z.2.1))).toReal) := by
      rw [hρE, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_toReal hKL]
    rw [eqR]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [sq_nonneg ((∫ w, w.2 a ∂(cond ν {w : Fin A × (Fin A → ℝ) | w.1 = a'})) -
      ∫ w, w.2 a ∂ν)]
  set F : Fin A × Fin A → ℝ≥0∞ := fun p =>
    klDiv ((cond ρ {z : RoundOutcome A | z.1 = p.1 ∧ z.2.2.1 = p.2}).map (fun z => z.2.1))
      ((cond ρ {z : RoundOutcome A | z.1 = p.1}).map (fun z => z.2.1)) with hF
  have hψ : Measurable (fun z : RoundOutcome A => (z.1, z.2.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))
  change _ ≤ ∫⁻ z, F (z.1, z.2.2.1) ∂ρ
  rw [← lintegral_map (measurable_of_countable F) hψ, lintegral_fintype, Fintype.sum_prod_type,
    ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg (fun a' _ => by positivity))]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun a' _ => by positivity)]
  refine Finset.sum_le_sum fun a' _ => ?_
  rw [Measure.map_apply hψ (measurableSet_singleton _), mul_comm (F _)]
  have hpre : (fun z : RoundOutcome A => (z.1, z.2.2.1)) ⁻¹' {(a, a')} =
      {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'} := by
    ext z; simp [Prod.ext_iff]
  rw [hpre]
  exact hterm a a'

end GPinsk

theorem solution {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (hμ : RewardsInUnitInterval μ) (π : BanditPolicy A) (T : ℕ)
    (hπ : IsPosteriorSampling μ sel π T) (t : ℕ) (ht : t < T) :
    ∀ᵐ h ∂histLaw μ π t,
      ENNReal.ofReal (∑ a, ∑ a', (π.select t h {a}).toReal * (π.select t h {a'}).toReal *
          (postMeanGiven μ sel π t h a' a - postMean μ sel π t h a) ^ 2) ≤
        rewardInfoGain μ sel π t h := by
  filter_upwards [roundLaw_select_posterior μ sel π t, select_eq_optPosterior μ sel π T hπ t ht,
    roundLaw_reward μ sel hμ π t] with h h1 h2 h3
  exact GPinsk.main (roundLaw μ sel π t h) (π.select t h) (posterior μ sel π t h) h1 h2 h3.1 h3.2
