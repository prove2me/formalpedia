-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.hard_instance_tv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:49:48.258834+00:00
-- url     : https://prove2.me/submissions/9e8c7f9f-d739-4f4b-839b-bf6e6197446a

import Theorems.hex_13.hex_67.Thm_IdentityTesting39_ExactRadius_head_poisson_hellinger
import Theorems.hex_88.hex_c7.Thm_WangRenyiEntropy_Noninteger_poisson_mixture_tv
import Definitions.hex_35.hex_97.Def_WangRenyiEntropy_Noninteger_HardInstance
import Definitions.hex_53.hex_56.Def_WangRenyiEntropy_Noninteger_Estimator
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace TVAux
lemma ofReal_abs_toReal (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    ENNReal.ofReal |a.toReal - b.toReal| = (a - b) + (b - a) := by
  rcases le_total a b with h | h
  · rw [tsub_eq_zero_of_le h, zero_add, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono hb h)),
      ← ENNReal.toReal_sub_of_le h hb, ENNReal.ofReal_toReal (by finiteness)]
  · rw [tsub_eq_zero_of_le h, add_zero,
      abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono ha h)),
      ← ENNReal.toReal_sub_of_le h ha, ENNReal.ofReal_toReal (by finiteness)]
lemma ofReal_abs_triangle (x y z : ℝ) :
    ENNReal.ofReal |x - z| ≤ ENNReal.ofReal |x - y| + ENNReal.ofReal |y - z| := by
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le x y z)
variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
lemma tv_comm (μ ν : Measure α) : MarkovChainCLT.tvDist μ ν = MarkovChainCLT.tvDist ν μ := by
  unfold MarkovChainCLT.tvDist
  congr 1; ext r
  constructor <;> rintro ⟨A, hA, rfl⟩ <;> exact ⟨A, hA, abs_sub_comm _ _⟩
lemma tsum_tsub_le_tv (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∑' x, (μ {x} - ν {x}) ≠ ⊤ ∧
    (∑' x, (μ {x} - ν {x})).toReal ≤ MarkovChainCLT.tvDist μ ν := by
  classical
  set A : Set α := {x | ν {x} < μ {x}}
  have hA : ∀ (ρ : Measure α), ρ A = ∑' x, A.indicator (fun x => ρ {x}) x := by
    intro ρ
    rw [← lintegral_indicator_one (Set.to_countable A).measurableSet, lintegral_countable']
    congr 1; ext x; by_cases hx : x ∈ A <;> simp [hx]
  have h2 : μ A = ν A + ∑' x, (μ {x} - ν {x}) := by
    rw [hA μ, hA ν, ← ENNReal.tsum_add]
    congr 1; ext x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      exact (add_tsub_cancel_of_le (le_of_lt hx)).symm
    · simp only [Set.indicator_of_notMem hx, zero_add]
      have : μ {x} ≤ ν {x} := not_lt.1 hx
      exact (tsub_eq_zero_of_le this).symm
  have hfin : ∑' x, (μ {x} - ν {x}) ≠ ⊤ := by
    intro h; rw [h, add_top] at h2; exact measure_ne_top μ A h2
  refine ⟨hfin, ?_⟩
  have hval : (∑' x, (μ {x} - ν {x})).toReal = (μ A).toReal - (ν A).toReal := by
    rw [h2, ENNReal.toReal_add (measure_ne_top ν A) hfin]; ring
  rw [hval]
  refine le_trans (le_abs_self _) (le_csSup ?_ ⟨A, (Set.to_countable A).measurableSet, rfl⟩)
  refine ⟨1, ?_⟩
  rintro r ⟨B, _, rfl⟩
  have a1 : (μ B).toReal ≤ 1 := by
    have := prob_le_one (μ := μ) (s := B)
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using this)
  have a2 : (ν B).toReal ≤ 1 := by
    have := prob_le_one (μ := ν) (s := B)
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using this)
  rw [abs_le]; constructor <;>
    linarith [ENNReal.toReal_nonneg (a := μ B), ENNReal.toReal_nonneg (a := ν B)]
lemma l1_eq (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∑' x, ENNReal.ofReal |(μ {x}).toReal - (ν {x}).toReal| =
      ∑' x, (μ {x} - ν {x}) + ∑' x, (ν {x} - μ {x}) := by
  rw [← ENNReal.tsum_add]
  congr 1; ext x
  exact ofReal_abs_toReal _ _ (measure_ne_top _ _) (measure_ne_top _ _)
lemma l1_le_two_tv (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∑' x, ENNReal.ofReal |(μ {x}).toReal - (ν {x}).toReal| ≤
      ENNReal.ofReal (2 * MarkovChainCLT.tvDist μ ν) := by
  rw [l1_eq]
  obtain ⟨h1, h1'⟩ := tsum_tsub_le_tv μ ν
  obtain ⟨h2, h2'⟩ := tsum_tsub_le_tv ν μ
  rw [← tv_comm] at h2'
  rw [two_mul, ENNReal.ofReal_add (le_trans ENNReal.toReal_nonneg h1')
    (le_trans ENNReal.toReal_nonneg h1')]
  gcongr
  · rw [← ENNReal.ofReal_toReal h1]; exact ENNReal.ofReal_le_ofReal h1'
  · rw [← ENNReal.ofReal_toReal h2]; exact ENNReal.ofReal_le_ofReal h2'
lemma tsum_singleton_eq_one (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑' x, μ {x} = 1 := by
  have := Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ] at this
  rw [this, measure_univ]
lemma l1_le_two (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∑' x, ENNReal.ofReal |(μ {x}).toReal - (ν {x}).toReal| ≤ 2 := by
  rw [l1_eq, ← one_add_one_eq_two]
  gcongr
  · calc ∑' x, (μ {x} - ν {x}) ≤ ∑' x, μ {x} := ENNReal.tsum_le_tsum fun x => tsub_le_self
      _ = 1 := tsum_singleton_eq_one μ
  · calc ∑' x, (ν {x} - μ {x}) ≤ ∑' x, ν {x} := ENNReal.tsum_le_tsum fun x => tsub_le_self
      _ = 1 := tsum_singleton_eq_one ν
lemma l1_mix_le {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π]
    {C : Type*} [Countable C] (F G : Ω → C → ℝ≥0∞)
    (hF : ∀ c, Measurable fun ω => F ω c) (hG : ∀ c, Measurable fun ω => G ω c)
    (hF1 : ∀ ω c, F ω c ≤ 1) (hG1 : ∀ ω c, G ω c ≤ 1) :
    ∑' c, ENNReal.ofReal |(∫⁻ ω, F ω c ∂π).toReal - (∫⁻ ω, G ω c ∂π).toReal| ≤
      ∫⁻ ω, ∑' c, ENNReal.ofReal |(F ω c).toReal - (G ω c).toReal| ∂π := by
  rw [lintegral_tsum (f := fun c ω => ENNReal.ofReal |(F ω c).toReal - (G ω c).toReal|)
    (fun c => ((((hF c).ennreal_toReal.sub (hG c).ennreal_toReal).abs).ennreal_ofReal).aemeasurable)]
  refine ENNReal.tsum_le_tsum fun c => ?_
  have hFi : Integrable (fun ω => (F ω c).toReal) π := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hF c).ennreal_toReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hF1 ω c)
  have hGi : Integrable (fun ω => (G ω c).toReal) π := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hG c).ennreal_toReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hG1 ω c)
  have eF : (∫⁻ ω, F ω c ∂π).toReal = ∫ ω, (F ω c).toReal ∂π :=
    (integral_toReal (hF c).aemeasurable
      (Filter.Eventually.of_forall fun ω => lt_of_le_of_lt (hF1 ω c) ENNReal.one_lt_top)).symm
  have eG : (∫⁻ ω, G ω c ∂π).toReal = ∫ ω, (G ω c).toReal ∂π :=
    (integral_toReal (hG c).aemeasurable
      (Filter.Eventually.of_forall fun ω => lt_of_le_of_lt (hG1 ω c) ENNReal.one_lt_top)).symm
  rw [eF, eG, ← integral_sub hFi hGi]
  have := ofReal_integral_eq_lintegral_ofReal (hFi.sub hGi).abs
    (Filter.Eventually.of_forall fun ω => abs_nonneg _)
  simp only [Pi.sub_apply] at this
  rw [← this]
  exact ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)
section Prod
variable {ι : Type*} [Fintype ι]
lemma tsum_prod_eq (h : ι → ℕ → ℝ≥0∞) (hfin : ∀ i, ∑' k, h i k ≠ ⊤) :
    ∑' c : ι → ℕ, ∏ i, h i (c i) = ∏ i, ∑' k, h i k := by
  let μ : ι → Measure ℕ := fun i => Measure.sum (fun k => h i k • Measure.dirac k)
  have hs : ∀ i k, μ i {k} = h i k := fun i k => by
    simp only [μ, Measure.sum_smul_dirac_singleton]
  have huniv : ∀ i, μ i Set.univ = ∑' k, h i k := fun i => by
    simp only [μ, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  haveI : ∀ i, IsFiniteMeasure (μ i) := fun i => ⟨by rw [huniv]; exact lt_top_iff_ne_top.2 (hfin i)⟩
  have hc : ∀ c : ι → ℕ, (Measure.pi μ) {c} = ∏ i, h i (c i) := fun c => by
    rw [Measure.pi_singleton]; simp only [hs]
  have := Measure.tsum_indicator_apply_singleton (Measure.pi μ) Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ] at this
  simp_rw [← hc]
  rw [this, Measure.pi_univ]
  simp only [huniv]
lemma ofReal_abs_le_add (x y : ℝ≥0∞) (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    ENNReal.ofReal |x.toReal - y.toReal| ≤ x + y := by
  rw [ofReal_abs_toReal x y hx hy]; gcongr <;> exact tsub_le_self
lemma l1_update [DecidableEq ι] (f g : ι → ℕ → ℝ≥0∞) (a : ι) (hfg : ∀ i, i ≠ a → f i = g i)
    (hf1 : ∀ i, ∑' k, f i k = 1) (hg1 : ∀ i, ∑' k, g i k = 1)
    (hft : ∀ i k, f i k ≠ ⊤) (hgt : ∀ i k, g i k ≠ ⊤) :
    ∑' c : ι → ℕ, ENNReal.ofReal |(∏ i, f i (c i)).toReal - (∏ i, g i (c i)).toReal| =
      ∑' k, ENNReal.ofReal |(f a k).toReal - (g a k).toReal| := by
  let e : ι → ℕ → ℝ≥0∞ := fun i k =>
    if i = a then ENNReal.ofReal |(f a k).toReal - (g a k).toReal| else f i k
  have hpt : ∀ c : ι → ℕ, ENNReal.ofReal |(∏ i, f i (c i)).toReal - (∏ i, g i (c i)).toReal| =
      ∏ i, e i (c i) := by
    intro c
    have hP : ∏ i ∈ Finset.univ.erase a, g i (c i) = ∏ i ∈ Finset.univ.erase a, f i (c i) :=
      Finset.prod_congr rfl fun i hi => by rw [hfg i (Finset.ne_of_mem_erase hi)]
    have hE : ∏ i ∈ Finset.univ.erase a, e i (c i) = ∏ i ∈ Finset.univ.erase a, f i (c i) :=
      Finset.prod_congr rfl fun i hi => by simp [e, Finset.ne_of_mem_erase hi]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ (fun i => e i (c i)) (Finset.mem_univ a), hP, hE]
    have hPt : ∏ i ∈ Finset.univ.erase a, f i (c i) ≠ ⊤ :=
      ENNReal.prod_ne_top fun i _ => hft i (c i)
    simp only [e, if_pos rfl]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← sub_mul, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_toReal hPt]
  simp_rw [hpt]
  have hefin : ∀ i, ∑' k, e i k ≠ ⊤ := by
    intro i
    by_cases hi : i = a
    · subst hi
      refine ne_top_of_le_ne_top (b := ∑' k, (f i k + g i k)) ?_ ?_
      · rw [ENNReal.tsum_add, hf1, hg1]; exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.one_ne_top⟩
      · exact ENNReal.tsum_le_tsum fun k => by simp only [e, if_pos rfl]; exact ofReal_abs_le_add _ _ (hft i k) (hgt i k)
    · simp only [e, if_neg hi, hf1]; exact ENNReal.one_ne_top
  rw [tsum_prod_eq e hefin, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  rw [Finset.prod_eq_one (fun i hi => by simp only [e, if_neg (Finset.ne_of_mem_erase hi), hf1]), mul_one]
  simp only [e, if_pos rfl]
lemma l1_prod_le (f g : ι → ℕ → ℝ≥0∞)
    (hf1 : ∀ i, ∑' k, f i k = 1) (hg1 : ∀ i, ∑' k, g i k = 1)
    (hft : ∀ i k, f i k ≠ ⊤) (hgt : ∀ i k, g i k ≠ ⊤) :
    ∑' c : ι → ℕ, ENNReal.ofReal |(∏ i, f i (c i)).toReal - (∏ i, g i (c i)).toReal| ≤
      ∑ i, ∑' k, ENNReal.ofReal |(f i k).toReal - (g i k).toReal| := by
  classical
  let hyb : Finset ι → ι → ℕ → ℝ≥0∞ := fun S i => if i ∈ S then g i else f i
  have key : ∀ S : Finset ι, ∑' c : ι → ℕ,
      ENNReal.ofReal |(∏ i, f i (c i)).toReal - (∏ i, hyb S i (c i)).toReal| ≤
      ∑ i ∈ S, ∑' k, ENNReal.ofReal |(f i k).toReal - (g i k).toReal| := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [hyb]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      calc _ ≤ ∑' c : ι → ℕ, (ENNReal.ofReal |(∏ i, f i (c i)).toReal - (∏ i, hyb S i (c i)).toReal| +
            ENNReal.ofReal |(∏ i, hyb S i (c i)).toReal - (∏ i, hyb (insert a S) i (c i)).toReal|) :=
            ENNReal.tsum_le_tsum fun c => ofReal_abs_triangle _ _ _
        _ = _ + _ := ENNReal.tsum_add
        _ ≤ _ := by
          rw [add_comm]
          gcongr
          rw [l1_update (hyb S) (hyb (insert a S)) a]
          · simp [hyb, ha]
          · intro i hi; simp [hyb, Finset.mem_insert, hi]
          · intro i; by_cases h : i ∈ S <;> simp [hyb, h, hf1, hg1]
          · intro i; by_cases h : i ∈ insert a S <;> simp only [hyb, h, if_true, if_false, hf1, hg1]
          · intro i k; by_cases h : i ∈ S <;> simp [hyb, h, hft, hgt]
          · intro i k; by_cases h : i ∈ insert a S <;> simp only [hyb, h, if_true, if_false] <;>
              first | exact hft i k | exact hgt i k
  have := key Finset.univ
  simpa [hyb] using this
end Prod
end TVAux
open MeasureTheory ProbabilityTheory WangRenyiEntropy.Noninteger
open scoped ENNReal
namespace TVAux
noncomputable def pm (x : ℝ) (k : ℕ) : ℝ≥0∞ := poissonMeasure (Real.toNNReal x) {k}
noncomputable def gg (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(max x 0)) * (max x 0) ^ k / (k.factorial : ℝ)
lemma pm_eq (x : ℝ) (k : ℕ) : pm x k = ENNReal.ofReal (gg k x) := by
  unfold pm gg
  rw [poissonMeasure_singleton, Real.coe_toNNReal']
lemma pm_meas (k : ℕ) : Measurable fun x => pm x k := by
  simp_rw [pm_eq]
  exact (by unfold gg; fun_prop : Continuous (gg k)).measurable.ennreal_ofReal
lemma pm_le_one (x : ℝ) (k : ℕ) : pm x k ≤ 1 := prob_le_one
lemma pm_ne_top (x : ℝ) (k : ℕ) : pm x k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (pm_le_one x k)
lemma pm_tsum (x : ℝ) : ∑' k, pm x k = 1 := tsum_singleton_eq_one _
lemma piPois_singleton {ι : Type*} [Fintype ι] (M : ℝ) (v : ι → ℝ) (c : ι → ℕ) :
    (Measure.pi fun i => poissonMeasure (Real.toNNReal (M * v i))) {c} = ∏ i, pm (M * v i) (c i) := by
  rw [Measure.pi_singleton]; rfl
lemma prod_split {d m : ℕ} (hmd : m ≤ d) (G : Fin d → ℝ≥0∞) :
    ∏ i, G i = (∏ j : Fin m, G (Fin.castLE hmd j)) * ∏ i : Fin d, (if (i : ℕ) < m then 1 else G i) := by
  have h1 : ∏ i, G i = ∏ i : Fin d, ((if (i : ℕ) < m then G i else 1) * (if (i : ℕ) < m then 1 else G i)) :=
    Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
  rw [h1, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_filter]
  have hf : Finset.univ.filter (fun i : Fin d => (i : ℕ) < m) =
      (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hmd) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨i, h⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
  rw [hf, Finset.prod_map]; rfl
noncomputable def qVec (d m s : ℕ) (t ER : ℝ) (U : Fin m → ℝ) : Fin d → ℝ := fun i =>
  if h : (i : ℕ) < m then t * U ⟨i, h⟩ else if (i : ℕ) < m + s then ER / s else 0
noncomputable def mixPm {K : ℝ} (ν : BoundedLaw K) (M t : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ u, pm (M * (t * u)) k ∂(ν.law : Measure ℝ)
noncomputable def fam {K : ℝ} (d m s : ℕ) (ν : BoundedLaw K) (M t ER : ℝ) : Fin d → ℕ → ℝ≥0∞ :=
  fun i k => if (i : ℕ) < m then mixPm ν M t k else pm (M * (if (i : ℕ) < m + s then ER / s else 0)) k
lemma mixPm_tsum {K : ℝ} (ν : BoundedLaw K) (M t : ℝ) : ∑' k, mixPm ν M t k = 1 := by
  unfold mixPm
  rw [← lintegral_tsum (f := fun k u => pm (M * (t * u)) k)
    (fun k => ((pm_meas k).comp (by fun_prop)).aemeasurable)]
  simp [pm_tsum]
lemma mixPm_le_one {K : ℝ} (ν : BoundedLaw K) (M t : ℝ) (k : ℕ) : mixPm ν M t k ≤ 1 := by
  unfold mixPm
  calc _ ≤ ∫⁻ _, 1 ∂(ν.law : Measure ℝ) := lintegral_mono fun u => pm_le_one _ _
    _ = 1 := by simp
lemma fam_tsum {K : ℝ} (d m s : ℕ) (ν : BoundedLaw K) (M t ER : ℝ) (i : Fin d) :
    ∑' k, fam d m s ν M t ER i k = 1 := by
  unfold fam; split_ifs
  · exact mixPm_tsum ν M t
  · exact pm_tsum _
  · exact pm_tsum _
lemma fam_ne_top {K : ℝ} (d m s : ℕ) (ν : BoundedLaw K) (M t ER : ℝ) (i : Fin d) (k : ℕ) :
    fam d m s ν M t ER i k ≠ ⊤ := by
  unfold fam; split_ifs
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top (mixPm_le_one ν M t k)
  all_goals exact pm_ne_top _ _
lemma qmix_eq {K : ℝ} (d m s : ℕ) (hms : m + s ≤ d) (ν : BoundedLaw K) (M t ER : ℝ)
    (c : Fin d → ℕ) :
    ∫⁻ U, (Measure.pi fun i => poissonMeasure (Real.toNNReal (M * qVec d m s t ER U i))) {c}
        ∂hardPrior m ν = ∏ i, fam d m s ν M t ER i (c i) := by
  have hmd : m ≤ d := by omega
  simp_rw [piPois_singleton]
  have hsplit : ∀ U : Fin m → ℝ, ∏ i, pm (M * qVec d m s t ER U i) (c i) =
      (∏ j : Fin m, pm (M * (t * U j)) (c (Fin.castLE hmd j))) *
        ∏ i : Fin d, (if (i : ℕ) < m then 1 else
          pm (M * (if (i : ℕ) < m + s then ER / s else 0)) (c i)) := by
    intro U
    rw [prod_split hmd]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp only [qVec, Fin.val_castLE, dif_pos j.isLt]
    · refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : (i : ℕ) < m
      · simp [h]
      · simp [h, qVec]
  simp_rw [hsplit]
  rw [lintegral_mul_const' _ _ (ENNReal.prod_ne_top fun i _ => by
    split_ifs <;> first | exact ENNReal.one_ne_top | exact pm_ne_top _ _)]
  have hind := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := hardPrior m ν) Finset.univ
    (fun j U => pm (M * (t * U j)) (c (Fin.castLE hmd j)))
    (iIndepFun_pi (X := fun j (u : ℝ) => pm (M * (t * u)) (c (Fin.castLE hmd j)))
      fun j => ((pm_meas _).comp (by fun_prop)).aemeasurable)
    (fun j => (pm_meas _).comp (by fun_prop))
  rw [hind]
  have heval : ∀ j : Fin m, ∫⁻ U, pm (M * (t * U j)) (c (Fin.castLE hmd j)) ∂hardPrior m ν =
      mixPm ν M t (c (Fin.castLE hmd j)) := by
    intro j
    have hmeas : Measurable fun u : ℝ => pm (M * (t * u)) (c (Fin.castLE hmd j)) :=
      (pm_meas _).comp (by fun_prop)
    have := (measurePreserving_eval (fun _ : Fin m => (ν.law : Measure ℝ)) j).lintegral_comp hmeas
    exact this
  simp_rw [heval]
  rw [prod_split hmd (fun i => fam d m s ν M t ER i (c i))]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [fam, j.isLt]
  · refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : (i : ℕ) < m <;> simp [fam, h]
end TVAux
open MeasureTheory ProbabilityTheory WangRenyiEntropy.Noninteger
open scoped ENNReal
namespace TVAux
lemma ae_mem' {B : ℝ} (ν : BoundedLaw B) :
    ∀ᵐ x ∂(ν.law : Measure ℝ), x ∈ Set.Icc 0 B := by
  rw [ae_iff]
  change (ν.law : Measure ℝ) (Set.Icc 0 B)ᶜ = 0
  rw [measure_compl measurableSet_Icc (measure_ne_top _ _), ν.supported, measure_univ, tsub_self]
noncomputable def pushLaw {B : ℝ} (ν : BoundedLaw B) (a : ℝ) (ha : 0 ≤ a) : BoundedLaw (a * B) where
  law := ν.law.map (f := fun u => a * u) (by fun_prop)
  supported := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (by fun_prop) measurableSet_Icc]
    apply le_antisymm prob_le_one
    rw [← ν.supported]
    apply measure_mono
    intro u hu
    simp only [Set.mem_Icc, Set.mem_preimage] at hu ⊢
    exact ⟨mul_nonneg ha hu.1, mul_le_mul_of_nonneg_left hu.2 ha⟩
lemma pushLaw_mass {B : ℝ} (ν : BoundedLaw B) (M t : ℝ) (ha : 0 ≤ M * t) (k : ℕ) :
    mixtureMass (pushLaw ν (M * t) ha) k = mixPm ν M t k := by
  unfold mixtureMass mixPm pushLaw
  simp only [ProbabilityMeasure.toMeasure_map]
  change ∫⁻ x, pm x k ∂(Measure.map (fun u => M * t * u) (ν.law : Measure ℝ)) = _
  rw [lintegral_map (pm_meas k) (by fun_prop)]
  congr 1; ext u; rw [mul_assoc]
lemma pushLaw_moment {B : ℝ} (ν : BoundedLaw B) (a : ℝ) (ha : 0 ≤ a) (j : ℕ) :
    WangRenyiEntropy.Noninteger.moment (pushLaw ν a ha) j = a ^ j * WangRenyiEntropy.Noninteger.moment ν j := by
  unfold WangRenyiEntropy.Noninteger.moment pushLaw
  simp only [ProbabilityMeasure.toMeasure_map]
  change ∫ x, x ^ (j : ℝ) ∂(Measure.map (fun u => a * u) (ν.law : Measure ℝ)) =
    a ^ j * ∫ x, x ^ (j : ℝ) ∂(ν.law : Measure ℝ)
  rw [integral_map (by fun_prop) (by fun_prop : Measurable fun x : ℝ => x ^ (j : ℝ)).aestronglyMeasurable]
  simp only [Real.rpow_natCast, mul_pow]
  exact integral_const_mul _ _
lemma sum_ite_lt {d m : ℕ} (hmd : m ≤ d) (x : ℝ≥0∞) :
    ∑ i : Fin d, (if (i : ℕ) < m then x else 0) = m * x := by
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < m then x else 0) d, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const]
  have : Finset.filter (fun n => n < m) (Finset.range d) = Finset.range m := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range, nsmul_eq_mul]
lemma claimB (K : ℕ) (hK : 1 ≤ K) (ν₀ ν₁ : BoundedLaw ((K : ℝ) ^ 2))
    (hmatch : MomentMatching K ν₀ ν₁) (d m s : ℕ) (hms : m + s ≤ d) (t M ER : ℝ)
    (ht : 0 < t) (hM : 0 ≤ M) (hsmall : 2 * Real.exp 1 * M * t * K < 1) :
    ∑' c : Fin d → ℕ, ENNReal.ofReal |(∏ i, fam d m s ν₀ M t ER i (c i)).toReal -
      (∏ i, fam d m s ν₁ M t ER i (c i)).toReal| ≤
      ENNReal.ofReal (2 * m * (2 * Real.exp 1 * M * t * K) ^ K) := by
  have hmd : m ≤ d := by omega
  refine le_trans (l1_prod_le _ _ (fam_tsum d m s ν₀ M t ER) (fam_tsum d m s ν₁ M t ER)
    (fam_ne_top d m s ν₀ M t ER) (fam_ne_top d m s ν₁ M t ER)) ?_
  set L := ∑' k, ENNReal.ofReal |(mixPm ν₀ M t k).toReal - (mixPm ν₁ M t k).toReal| with hL
  have hterm : ∀ i : Fin d, ∑' k, ENNReal.ofReal |(fam d m s ν₀ M t ER i k).toReal -
      (fam d m s ν₁ M t ER i k).toReal| = if (i : ℕ) < m then L else 0 := by
    intro i
    by_cases h : (i : ℕ) < m
    · simp only [fam, h, if_true]; exact hL.symm
    · simp [fam, h]
  simp_rw [hterm]
  rw [sum_ite_lt hmd]
  have ha : 0 ≤ M * t := mul_nonneg hM ht.le
  have hMK : 0 ≤ M * t * (K : ℝ) ^ 2 := by positivity
  have hmatch' : MomentMatching K (pushLaw ν₀ (M * t) ha) (pushLaw ν₁ (M * t) ha) := by
    intro j hj1 hj2
    rw [pushLaw_moment, pushLaw_moment, hmatch j hj1 hj2]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hlarge : 2 * Real.exp 1 * (M * t * (K : ℝ) ^ 2) < (K : ℝ) := by
    have := mul_lt_mul_of_pos_right hsmall hKpos
    nlinarith
  have htv := poisson_mixture_tv (M * t * (K : ℝ) ^ 2) hMK K hK _ _ hmatch' hlarge
  have hLeq : L = 2 * mixtureTV (pushLaw ν₀ (M * t) ha) (pushLaw ν₁ (M * t) ha) := by
    unfold mixtureTV
    simp only [pushLaw_mass]
    rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hval : 2 * Real.exp 1 * (M * t * (K : ℝ) ^ 2) / K = 2 * Real.exp 1 * M * t * K := by
    field_simp
  rw [hval] at htv
  rw [hLeq]
  have h0 : 0 ≤ (2 * Real.exp 1 * M * t * K) ^ K := by positivity
  calc (m : ℝ≥0∞) * (2 * mixtureTV _ _) ≤ m * (2 * ENNReal.ofReal ((2 * Real.exp 1 * M * t * K) ^ K)) := by
        gcongr
    _ = _ := by
        rw [show (2 : ℝ) * m * (2 * Real.exp 1 * M * t * K) ^ K =
          (m : ℝ) * (2 * (2 * Real.exp 1 * M * t * K) ^ K) by ring,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
end TVAux
open MeasureTheory ProbabilityTheory WangRenyiEntropy.Noninteger
open scoped ENNReal
namespace TVAux
lemma goodSet_meas (m : ℕ) (t : ℝ) :
    MeasurableSet {U : Fin m → ℝ | (∀ j, 0 ≤ U j) ∧ 1 / 2 ≤ hardRemainder t U} := by
  have h1 : MeasurableSet {U : Fin m → ℝ | ∀ j, 0 ≤ U j} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_pi_apply j)
  have h2 : MeasurableSet {U : Fin m → ℝ | 1 / 2 ≤ hardRemainder t U} :=
    measurableSet_le measurable_const (by unfold hardRemainder; fun_prop)
  exact h1.inter h2
lemma hardVec_meas (d m s : ℕ) (t : ℝ) (i : Fin d) :
    Measurable fun U : Fin m → ℝ => hardVec d m s t U i := by
  unfold hardVec
  refine Measurable.ite (goodSet_meas m t) ?_ measurable_const
  by_cases h : (i : ℕ) < m
  · simp only [h, dif_pos]; fun_prop
  · simp only [h, dif_neg, not_false_eq_true]
    by_cases h' : (i : ℕ) < m + s
    · simp only [h', if_true]; unfold hardRemainder; fun_prop
    · simp only [h', if_false]; exact measurable_const
lemma qVec_meas (d m s : ℕ) (t ER : ℝ) (i : Fin d) :
    Measurable fun U : Fin m → ℝ => qVec d m s t ER U i := by
  unfold qVec
  by_cases h : (i : ℕ) < m
  · simp only [h, dif_pos]; fun_prop
  · simp only [h, dif_neg, not_false_eq_true]; exact measurable_const
lemma piPois_meas {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] (M : ℝ) (v : Ω → ι → ℝ)
    (hv : ∀ i, Measurable fun ω => v ω i) (c : ι → ℕ) :
    Measurable fun ω => (Measure.pi fun i => poissonMeasure (Real.toNNReal (M * v ω i))) {c} := by
  simp_rw [piPois_singleton]
  exact Finset.measurable_prod _ fun i _ => (pm_meas _).comp (measurable_const.mul (hv i))
lemma sqdiff_sum (d m s : ℕ) (hs : 1 ≤ s) (hms : m + s ≤ d) (a : Fin m → ℝ) (x y : ℝ) :
    ∑ i : Fin d, (Real.sqrt (if h : (i : ℕ) < m then a ⟨i, h⟩ else if (i : ℕ) < m + s then x / s else 0) -
      Real.sqrt (if h : (i : ℕ) < m then a ⟨i, h⟩ else if (i : ℕ) < m + s then y / s else 0)) ^ 2 =
    (Real.sqrt x - Real.sqrt y) ^ 2 := by
  set C := (Real.sqrt (x / s) - Real.sqrt (y / s)) ^ 2 with hC
  have hterm : ∀ i : Fin d, (Real.sqrt (if h : (i : ℕ) < m then a ⟨i, h⟩ else
      if (i : ℕ) < m + s then x / s else 0) -
      Real.sqrt (if h : (i : ℕ) < m then a ⟨i, h⟩ else if (i : ℕ) < m + s then y / s else 0)) ^ 2 =
      (fun n : ℕ => if n ∈ Finset.Ico m (m + s) then C else 0) i := by
    intro i
    simp only [Finset.mem_Ico]
    by_cases h : (i : ℕ) < m
    · have : ¬ m ≤ (i : ℕ) := by omega
      simp [h, this]
    · have : m ≤ (i : ℕ) := by omega
      by_cases h' : (i : ℕ) < m + s
      · simp [h, h', this, hC]
      · simp [h, h']
  rw [Finset.sum_congr rfl fun i _ => hterm i,
    Fin.sum_univ_eq_sum_range (fun n => if n ∈ Finset.Ico m (m + s) then C else 0) d,
    Finset.sum_ite_mem, Finset.sum_const]
  have : Finset.range d ∩ Finset.Ico m (m + s) = Finset.Ico m (m + s) := by
    ext n; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs'.le
  have hpos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs'
  rw [hC, Real.sqrt_div' _ hs'.le, Real.sqrt_div' _ hs'.le, div_sub_div_same, div_pow, hsq]
  field_simp
lemma sqrt_diff_le (R ER : ℝ) (hR : 0 ≤ R) (hER : 4 / 5 ≤ ER) :
    |Real.sqrt R - Real.sqrt ER| ≤ 9 / 8 * |R - ER| := by
  have h89 : (8 / 9 : ℝ) ≤ Real.sqrt ER := by
    rw [show (8 / 9 : ℝ) = Real.sqrt ((8 / 9) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hfac : R - ER = (Real.sqrt R - Real.sqrt ER) * (Real.sqrt R + Real.sqrt ER) := by
    have := Real.sq_sqrt hR; have := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ ER); nlinarith
  rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt R + Real.sqrt ER)]
  have h0 := abs_nonneg (Real.sqrt R - Real.sqrt ER)
  have := Real.sqrt_nonneg R
  nlinarith
lemma good_bound (d m s : ℕ) (hs : 1 ≤ s) (hms : m + s ≤ d) (t M ER : ℝ) (hM : 0 ≤ M)
    (hER : 4 / 5 ≤ ER) (U : Fin m → ℝ) (hU : (∀ j, 0 ≤ U j) ∧ 1 / 2 ≤ hardRemainder t U) :
    ∑' c : Fin d → ℕ, ENNReal.ofReal
      |((Measure.pi fun i => poissonMeasure (Real.toNNReal (M * hardVec d m s t U i))) {c}).toReal -
      ((Measure.pi fun i => poissonMeasure (Real.toNNReal (M * qVec d m s t ER U i))) {c}).toReal| ≤
    ENNReal.ofReal (9 / 4 * Real.sqrt M * |hardRemainder t U - ER|) := by
  refine le_trans (l1_le_two_tv _ _) (ENNReal.ofReal_le_ofReal ?_)
  have hH := IdentityTesting39.ExactRadius.head_poisson_hellinger M hM
    (hardVec d m s t U) (qVec d m s t ER U)
  have e : ∀ i : Fin d, hardVec d m s t U i = (if h : (i : ℕ) < m then t * U ⟨i, h⟩ else
      if (i : ℕ) < m + s then hardRemainder t U / s else 0) := fun i => by
    simp only [hardVec, if_pos hU]
  have hsum : ∑ i, (Real.sqrt (hardVec d m s t U i) - Real.sqrt (qVec d m s t ER U i)) ^ 2 =
      (Real.sqrt (hardRemainder t U) - Real.sqrt ER) ^ 2 := by
    simp_rw [e]; unfold qVec
    exact sqdiff_sum d m s hs hms (fun j => t * U j) _ _
  rw [hsum, Real.sqrt_mul hM, Real.sqrt_sq_eq_abs] at hH
  change MarkovChainCLT.tvDist (Measure.pi fun i => poissonMeasure (Real.toNNReal (M * hardVec d m s t U i)))
    (Measure.pi fun i => poissonMeasure (Real.toNNReal (M * qVec d m s t ER U i))) ≤ _ at hH
  have hsd := sqrt_diff_le (hardRemainder t U) ER (by linarith [hU.2]) hER
  have := Real.sqrt_nonneg M
  calc 2 * MarkovChainCLT.tvDist _ _ ≤ 2 * (Real.sqrt M * |Real.sqrt (hardRemainder t U) - Real.sqrt ER|) := by
        linarith
    _ ≤ 2 * (Real.sqrt M * (9 / 8 * |hardRemainder t U - ER|)) := by gcongr
    _ = _ := by ring
instance hardPrior_prob {B : ℝ} (m : ℕ) (ν : BoundedLaw B) : IsProbabilityMeasure (hardPrior m ν) := by
  unfold hardPrior; infer_instance
lemma coord_ae {B : ℝ} (m : ℕ) (ν : BoundedLaw B) :
    ∀ᵐ U ∂hardPrior m ν, ∀ j, U j ∈ Set.Icc 0 B := by
  rw [ae_all_iff]; intro j
  unfold hardPrior
  exact (measurePreserving_eval (fun _ : Fin m => (ν.law : Measure ℝ)) j).quasiMeasurePreserving.ae
    (ae_mem' ν)
lemma coord_memLp {B : ℝ} (m : ℕ) (ν : BoundedLaw B) (j : Fin m) :
    MemLp (fun U : Fin m → ℝ => U j) 2 (hardPrior m ν) := by
  refine MemLp.of_bound (measurable_pi_apply j).aestronglyMeasurable |B| ?_
  filter_upwards [coord_ae m ν] with U hU
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(hU j).1, (hU j).2, le_abs_self B, neg_abs_le B]
lemma coord_integral {B : ℝ} (m : ℕ) (ν : BoundedLaw B) (j : Fin m) :
    ∫ U, U j ∂hardPrior m ν = moment ν 1 := by
  have hmp := measurePreserving_eval (fun _ : Fin m => (ν.law : Measure ℝ)) j
  unfold WangRenyiEntropy.Noninteger.moment
  simp only [Real.rpow_eq_pow, Real.rpow_one]
  rw [← hmp.map_eq]
  exact (integral_map (μ := Measure.pi fun _ : Fin m => (ν.law : Measure ℝ))
    (measurable_pi_apply j).aemeasurable (f := fun x : ℝ => x) aestronglyMeasurable_id).symm
lemma coord_var {B : ℝ} (m : ℕ) (ν : BoundedLaw B) (j : Fin m) :
    variance (fun U : Fin m → ℝ => U j) (hardPrior m ν) ≤ moment ν 2 := by
  have hmp := measurePreserving_eval (fun _ : Fin m => (ν.law : Measure ℝ)) j
  unfold hardPrior
  rw [← variance_id_map (measurable_pi_apply j).aemeasurable]
  change variance id (Measure.map (Function.eval j) (Measure.pi fun _ : Fin m => (ν.law : Measure ℝ))) ≤ _
  rw [hmp.map_eq]
  refine le_trans (variance_le_expectation_sq aestronglyMeasurable_id) (le_of_eq ?_)
  unfold WangRenyiEntropy.Noninteger.moment
  simp only [Real.rpow_eq_pow, Real.rpow_two]
  rfl
lemma second_moment {B : ℝ} (m : ℕ) (ν : BoundedLaw B) (h2 : moment ν 2 ≤ 2) :
    ∫ U, (∑ j, U j - m * moment ν 1) ^ 2 ∂hardPrior m ν ≤ 2 * m := by
  have hS : MemLp (fun U : Fin m → ℝ => ∑ j, U j) 2 (hardPrior m ν) :=
    memLp_finsetSum _ fun j _ => coord_memLp m ν j
  have hmean : ∫ U, ∑ j, U j ∂hardPrior m ν = m * moment ν 1 := by
    rw [integral_finsetSum _ fun j _ => (coord_memLp m ν j).integrable one_le_two]
    simp [coord_integral]
  have hvar : variance (fun U : Fin m → ℝ => ∑ j, U j) (hardPrior m ν) =
      ∑ j, variance (fun U : Fin m → ℝ => U j) (hardPrior m ν) := by
    have hfun : (fun U : Fin m → ℝ => ∑ j, U j) = ∑ j, (fun U : Fin m → ℝ => U j) := by
      ext U; simp [Finset.sum_apply]
    rw [hfun]
    refine IndepFun.variance_sum (fun j _ => coord_memLp m ν j) ?_
    intro i _ j _ hij
    have hind := iIndepFun_pi (μ := fun _ : Fin m => (ν.law : Measure ℝ))
      (X := fun _ (u : ℝ) => u) (fun _ => aemeasurable_id)
    exact hind.indepFun hij
  rw [variance_eq_integral hS.aestronglyMeasurable.aemeasurable, hmean] at hvar
  rw [hvar]
  calc ∑ j, variance (fun U : Fin m → ℝ => U j) (hardPrior m ν) ≤ ∑ _j : Fin m, (2 : ℝ) :=
        Finset.sum_le_sum fun j _ => (coord_var m ν j).trans h2
    _ = 2 * m := by simp [mul_comm]
theorem claimA {B : ℝ} (d m s : ℕ) (hs : 1 ≤ s) (hms : m + s ≤ d) (ν : BoundedLaw B)
    (h2 : moment ν 2 ≤ 2) (t M : ℝ) (ht : 0 < t) (hM : 0 ≤ M)
    (hER : 4 / 5 ≤ 1 - m * t * moment ν 1) :
    ∑' c : Fin d → ℕ, ENNReal.ofReal |(hardCountMixture d m s t M (hardPrior m ν) c).toReal -
      (∫⁻ U, (Measure.pi fun i => poissonMeasure (Real.toNNReal
        (M * qVec d m s t (1 - m * t * moment ν 1) U i))) {c} ∂hardPrior m ν).toReal| ≤
    ENNReal.ofReal (48 * m * t ^ 2 + 4 * Real.sqrt (M * m * t ^ 2)) := by
  set ER := 1 - m * t * moment ν 1 with hERdef
  set π := hardPrior m ν with hπ
  unfold hardCountMixture
  refine le_trans (l1_mix_le π _ _ (fun c => piPois_meas M _ (hardVec_meas d m s t) c)
    (fun c => piPois_meas M _ (qVec_meas d m s t ER) c) (fun _ _ => prob_le_one)
    (fun _ _ => prob_le_one)) ?_
  set G := {U : Fin m → ℝ | (∀ j, 0 ≤ U j) ∧ 1 / 2 ≤ hardRemainder t U} with hG
  have hGm : MeasurableSet G := goodSet_meas m t
  have hpt : ∀ U, ∑' c : Fin d → ℕ, ENNReal.ofReal
      |((Measure.pi fun i => poissonMeasure (Real.toNNReal (M * hardVec d m s t U i))) {c}).toReal -
      ((Measure.pi fun i => poissonMeasure (Real.toNNReal (M * qVec d m s t ER U i))) {c}).toReal| ≤
      Gᶜ.indicator (fun _ => (2 : ℝ≥0∞)) U +
        ENNReal.ofReal (9 / 4 * Real.sqrt M * |hardRemainder t U - ER|) := by
    intro U
    by_cases hU : U ∈ G
    · rw [Set.indicator_of_notMem (by simpa using hU), zero_add]
      exact good_bound d m s hs hms t M ER hM hER U hU
    · rw [Set.indicator_of_mem hU]; exact le_trans (l1_le_two _ _) le_self_add
  refine le_trans (lintegral_mono hpt) ?_
  rw [lintegral_add_left (measurable_const.indicator hGm.compl), lintegral_indicator_const hGm.compl]
  set Y : (Fin m → ℝ) → ℝ := fun U => hardRemainder t U - ER with hYdef
  have hYeq : Y = fun U => -t * (∑ j, U j - m * moment ν 1) := by
    funext U; simp only [hYdef, hardRemainder, hERdef]; ring
  have hS : MemLp (fun U : Fin m → ℝ => ∑ j, U j) 2 π :=
    memLp_finsetSum _ fun j _ => coord_memLp m ν j
  have hYL : MemLp Y 2 π := by
    rw [hYeq]; exact (hS.sub (memLp_const _)).const_mul _
  have hY2 : ∫ U, Y U ^ 2 ∂π ≤ 2 * m * t ^ 2 := by
    have : ∫ U, Y U ^ 2 ∂π = t ^ 2 * ∫ U, (∑ j, U j - m * moment ν 1) ^ 2 ∂π := by
      rw [hYeq, ← integral_const_mul]; congr 1; ext U; ring
    rw [this]
    have := second_moment m ν h2
    nlinarith [sq_nonneg t]
  have hbad : π Gᶜ ≤ ENNReal.ofReal (24 * m * t ^ 2) := by
    have hsub : Gᶜ ≤ᵐ[π] {U | 9 / 100 ≤ Y U ^ 2} := by
      filter_upwards [coord_ae m ν] with U hU hUc
      have hR : hardRemainder t U < 1 / 2 := by
        by_contra hc
        exact hUc ⟨fun j => (hU j).1, not_lt.mp hc⟩
      show 9 / 100 ≤ (hardRemainder t U - ER) ^ 2
      nlinarith
    refine le_trans (measure_mono_ae hsub) ?_
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := π) (Filter.Eventually.of_forall fun U => sq_nonneg (Y U))
      hYL.integrable_sq (9 / 100)
    rw [← ENNReal.ofReal_toReal (measure_ne_top π _)]
    apply ENNReal.ofReal_le_ofReal
    rw [measureReal_def] at hmk
    have := ENNReal.toReal_nonneg (a := π {U | 9 / 100 ≤ Y U ^ 2})
    nlinarith [sq_nonneg t]
  have hYabs : ∫ U, |Y U| ∂π ≤ Real.sqrt (2 * m * t ^ 2) := by
    have hv := variance_nonneg (fun U => |Y U|) π
    rw [variance_eq_sub (X := fun U => |Y U|) hYL.abs] at hv
    have hsq : ∫ U, ((fun U => |Y U|) ^ 2) U ∂π = ∫ U, Y U ^ 2 ∂π := by
      congr 1; ext U; simp [sq_abs]
    rw [hsq] at hv
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    linarith
  have hlin : ∫⁻ U, ENNReal.ofReal (9 / 4 * Real.sqrt M * |hardRemainder t U - ER|) ∂π ≤
      ENNReal.ofReal (9 / 4 * Real.sqrt M * Real.sqrt (2 * m * t ^ 2)) := by
    have hint : Integrable (fun U => 9 / 4 * Real.sqrt M * |Y U|) π :=
      (hYL.integrable one_le_two).abs.const_mul _
    have := ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun U => by positivity)
    change ∫⁻ U, ENNReal.ofReal (9 / 4 * Real.sqrt M * |Y U|) ∂π ≤ _
    rw [← this]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hYabs (by positivity)
  calc 2 * π Gᶜ + ∫⁻ U, ENNReal.ofReal (9 / 4 * Real.sqrt M * |hardRemainder t U - ER|) ∂π
      ≤ 2 * ENNReal.ofReal (24 * m * t ^ 2) +
        ENNReal.ofReal (9 / 4 * Real.sqrt M * Real.sqrt (2 * m * t ^ 2)) := by gcongr
    _ = ENNReal.ofReal (48 * m * t ^ 2 + 9 / 4 * Real.sqrt M * Real.sqrt (2 * m * t ^ 2)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), show (48 : ℝ) * m * t ^ 2 =
          2 * (24 * m * t ^ 2) by ring, ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have e1 : Real.sqrt M * Real.sqrt (2 * m * t ^ 2) =
            Real.sqrt 2 * Real.sqrt (M * m * t ^ 2) := by
          rw [← Real.sqrt_mul hM, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; congr 1; ring
        have e2 : Real.sqrt 2 ≤ 16 / 9 := by
          rw [show (16 / 9 : ℝ) = Real.sqrt ((16 / 9) ^ 2) by rw [Real.sqrt_sq]; norm_num]
          exact Real.sqrt_le_sqrt (by norm_num)
        have := Real.sqrt_nonneg (M * m * t ^ 2)
        rw [mul_assoc (9 / 4 : ℝ), e1]
        nlinarith
end TVAux
open MeasureTheory ProbabilityTheory WangRenyiEntropy.Noninteger
open scoped ENNReal
theorem solution (K : ℕ) (hK : 1 ≤ K) (ν₀ ν₁ : BoundedLaw ((K : ℝ) ^ 2))
    (hmatch : MomentMatching K ν₀ ν₁) (h2₀ : WangRenyiEntropy.Noninteger.moment ν₀ 2 ≤ 2)
    (h2₁ : WangRenyiEntropy.Noninteger.moment ν₁ 2 ≤ 2)
    (d m s : ℕ) (hs : 1 ≤ s) (hms : m + s ≤ d) (t M : ℝ) (ht : 0 < t) (hM : 0 ≤ M)
    (hER : 4 / 5 ≤ 1 - m * t * WangRenyiEntropy.Noninteger.moment ν₀ 1)
    (hsmall : 2 * Real.exp 1 * M * t * K < 1) :
    ∑' c : Fin d → ℕ, ENNReal.ofReal |(hardCountMixture d m s t M (hardPrior m ν₀) c).toReal -
        (hardCountMixture d m s t M (hardPrior m ν₁) c).toReal| ≤
      ENNReal.ofReal (tvBound m K t M) := by
  have hμ : WangRenyiEntropy.Noninteger.moment ν₁ 1 = WangRenyiEntropy.Noninteger.moment ν₀ 1 :=
    by have := (hmatch 1 le_rfl hK).symm; simpa using this
  have hA0 := TVAux.claimA d m s hs hms ν₀ h2₀ t M ht hM hER
  have hA1 := TVAux.claimA d m s hs hms ν₁ h2₁ t M ht hM (by rw [hμ]; exact hER)
  rw [hμ] at hA1
  simp only [TVAux.qmix_eq d m s hms] at hA0 hA1
  have hB := TVAux.claimB K hK ν₀ ν₁ hmatch d m s hms t M
    (1 - m * t * WangRenyiEntropy.Noninteger.moment ν₀ 1) ht hM hsmall
  set P0 := fun c => (hardCountMixture d m s t M (hardPrior m ν₀) c).toReal
  set P1 := fun c => (hardCountMixture d m s t M (hardPrior m ν₁) c).toReal
  set Q0 := fun c : Fin d → ℕ => (∏ i, TVAux.fam d m s ν₀ M t
    (1 - m * t * WangRenyiEntropy.Noninteger.moment ν₀ 1) i (c i)).toReal
  set Q1 := fun c : Fin d → ℕ => (∏ i, TVAux.fam d m s ν₁ M t
    (1 - m * t * WangRenyiEntropy.Noninteger.moment ν₀ 1) i (c i)).toReal
  have hA1' : ∑' c, ENNReal.ofReal |Q1 c - P1 c| ≤
      ENNReal.ofReal (48 * m * t ^ 2 + 4 * Real.sqrt (M * m * t ^ 2)) := by
    simp_rw [abs_sub_comm (Q1 _)]; exact hA1
  calc ∑' c, ENNReal.ofReal |P0 c - P1 c|
      ≤ ∑' c, (ENNReal.ofReal |P0 c - Q0 c| + ENNReal.ofReal |Q0 c - Q1 c| +
          ENNReal.ofReal |Q1 c - P1 c|) := by
        refine ENNReal.tsum_le_tsum fun c => ?_
        refine le_trans (TVAux.ofReal_abs_triangle _ (Q1 c) _) ?_
        gcongr
        exact TVAux.ofReal_abs_triangle _ _ _
    _ = ∑' c, ENNReal.ofReal |P0 c - Q0 c| + ∑' c, ENNReal.ofReal |Q0 c - Q1 c| +
          ∑' c, ENNReal.ofReal |Q1 c - P1 c| := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add]
    _ ≤ ENNReal.ofReal (48 * m * t ^ 2 + 4 * Real.sqrt (M * m * t ^ 2)) +
          ENNReal.ofReal (2 * m * (2 * Real.exp 1 * M * t * K) ^ K) +
          ENNReal.ofReal (48 * m * t ^ 2 + 4 * Real.sqrt (M * m * t ^ 2)) := by
        gcongr
    _ = ENNReal.ofReal (tvBound m K t M) := by
        have h1 : 0 ≤ 48 * (m : ℝ) * t ^ 2 + 4 * Real.sqrt (M * m * t ^ 2) := by positivity
        have h2 : 0 ≤ 2 * (m : ℝ) * (2 * Real.exp 1 * M * t * K) ^ K := by positivity
        rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (by positivity) h1]
        congr 1; unfold tvBound; ring
