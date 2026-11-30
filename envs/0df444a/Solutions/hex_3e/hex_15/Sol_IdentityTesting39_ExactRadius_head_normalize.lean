-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.head_normalize
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:06:58.420984+00:00
-- url     : https://prove2.me/submissions/258bab90-6550-4162-9306-7ea9515e25bb

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments
import Theorems.hex_13.hex_67.Thm_IdentityTesting39_ExactRadius_head_poisson_hellinger
import Theorems.hex_86.hex_ac.Thm_IdentityTesting39_ExactRadius_eq_7_tv_branches

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open IdentityTesting39.ExactRadius

namespace HEADNorm

lemma measurable_po_single (n : ℝ) (k : ℕ) :
    Measurable (fun t : ℝ => poissonMeasure (Real.toNNReal (n * t)) {k}) := by
  simp_rw [poissonMeasure_singleton]
  apply ENNReal.measurable_ofReal.comp
  fun_prop

lemma pe_singleton {ι : Type} [Fintype ι] (n : ℝ) (p : ι → ℝ) (x : ι → ℕ) :
    poissonExperiment n p {x} = ∏ i, poissonMeasure (Real.toNNReal (n * p i)) {x i} := by
  unfold poissonExperiment; rw [Measure.pi_singleton]

lemma measurable_pe {ι : Type} [Fintype ι] (n : ℝ) (A : Set (ι → ℕ)) :
    Measurable (fun p : ι → ℝ => poissonExperiment n p A) := by
  have h : ∀ p : ι → ℝ, poissonExperiment n p A =
      ∑' x, A.indicator (fun x => ∏ i, poissonMeasure (Real.toNNReal (n * p i)) {x i}) x := by
    intro p
    rw [← (poissonExperiment n p).tsum_indicator_apply_singleton A (Set.to_countable A).measurableSet]
    congr 1; funext x; simp only [Set.indicator]; split_ifs <;> simp [pe_singleton]
  simp_rw [h]
  refine Measurable.tsum (fun x => ?_)
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx]
    exact Finset.measurable_prod _ (fun i _ => (measurable_po_single n (x i)).comp (measurable_pi_apply i))
  · simp only [Set.indicator_of_notMem hx]; exact measurable_const

lemma pe_tsum {ι : Type} [Fintype ι] (n : ℝ) (p : ι → ℝ) (A : Set (ι → ℕ)) :
    poissonExperiment n p A =
      ∑' x, A.indicator (fun x => ∏ i, poissonMeasure (Real.toNNReal (n * p i)) {x i}) x := by
  rw [← (poissonExperiment n p).tsum_indicator_apply_singleton A (Set.to_countable A).measurableSet]
  congr 1; funext x; simp only [Set.indicator]; split_ifs <;> simp [pe_singleton]

lemma mix_apply {ι : Type} [Fintype ι] (n : ℝ) (ν : Measure (ι → ℝ)) (A : Set (ι → ℕ)) :
    poissonMixture n ν A = ∫⁻ p, poissonExperiment n p A ∂ν := by
  unfold poissonMixture
  rw [Measure.sum_apply _ (Set.to_countable A).measurableSet]
  simp_rw [pe_tsum]
  rw [lintegral_tsum]
  · congr 1; funext x
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx]
  · intro x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      exact (Finset.measurable_prod _ (fun i _ =>
        (measurable_po_single n (x i)).comp (measurable_pi_apply i))).aemeasurable
    · simp only [Set.indicator_of_notMem hx]; exact aemeasurable_const

lemma spm_singleton (n : ℝ) (ν : Measure ℝ) (m : ℕ) :
    scalarPoissonMixture n ν {m} = ∫⁻ u, poissonMeasure (Real.toNNReal (n*u)) {m} ∂ν := by
  unfold scalarPoissonMixture; exact Measure.sum_smul_dirac_singleton

lemma spm_prob (n : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (scalarPoissonMixture n ν) := by
  constructor
  rw [← (scalarPoissonMixture n ν).tsum_indicator_apply_singleton Set.univ MeasurableSet.univ]
  simp only [Set.indicator_univ, spm_singleton]
  rw [← lintegral_tsum (fun m => (measurable_po_single n m).aemeasurable)]
  have : ∀ u : ℝ, ∑' m, poissonMeasure (Real.toNNReal (n*u)) {m} = 1 := by
    intro u
    have h := (poissonMeasure (Real.toNNReal (n*u))).tsum_indicator_apply_singleton Set.univ
      MeasurableSet.univ
    simp only [Set.indicator_univ, measure_univ] at h
    exact h
  simp [this]

lemma mix1_apply {ι : Type} [Fintype ι] [DecidableEq ι] (n c : ℝ) (i₀ : ι) (μ : ι → Measure ℝ)
    [hμ : ∀ i, IsProbabilityMeasure (μ i)] (A : Set (ι → ℕ)) :
    haveI : ∀ i, SigmaFinite (if i = i₀ then poissonMeasure (Real.toNNReal (n*c))
        else scalarPoissonMixture n (μ i)) := fun i => by
      split_ifs
      · infer_instance
      · haveI := spm_prob n (μ i); infer_instance
    ∫⁻ U, poissonExperiment n (fun i => if i = i₀ then c else U i) A ∂(Measure.pi μ) =
      Measure.pi (fun i => if i = i₀ then poissonMeasure (Real.toNNReal (n*c))
        else scalarPoissonMixture n (μ i)) A := by
  haveI : ∀ i, SigmaFinite (if i = i₀ then poissonMeasure (Real.toNNReal (n*c))
        else scalarPoissonMixture n (μ i)) := fun i => by
      split_ifs
      · infer_instance
      · haveI := spm_prob n (μ i); infer_instance
  rw [← (Measure.pi _).tsum_indicator_apply_singleton A (Set.to_countable A).measurableSet]
  simp_rw [pe_tsum]
  rw [lintegral_tsum]
  swap
  · intro x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      refine (Finset.measurable_prod _ (fun i _ => ?_)).aemeasurable
      exact (measurable_po_single n (x i)).comp (by
        by_cases h : i = i₀
        · simp only [h, if_pos]; exact measurable_const
        · simp only [h, if_false]; exact measurable_pi_apply i)
    · simp only [Set.indicator_of_notMem hx]; exact aemeasurable_const
  congr 1; funext x
  by_cases hx : x ∈ A
  swap
  · simp [Set.indicator_of_notMem hx]
  simp only [Set.indicator_of_mem hx]
  rw [Measure.pi_singleton]
  let f : ι → ℝ → ℝ≥0∞ := fun i t => if i = i₀ then poissonMeasure (Real.toNNReal (n*c)) {x i}
    else poissonMeasure (Real.toNNReal (n*t)) {x i}
  have hf : ∀ U : ι → ℝ, (∏ i, poissonMeasure (Real.toNNReal (n * (if i = i₀ then c else U i))) {x i})
      = ∏ i, f i (U i) := by
    intro U; apply Finset.prod_congr rfl; intro i _; by_cases h : i = i₀ <;> simp [f, h]
  simp_rw [hf]
  have hfm : ∀ i, Measurable (f i) := by
    intro i; by_cases h : i = i₀
    · simp only [f, h, if_true]; exact measurable_const
    · simp only [f, h, if_false]; exact measurable_po_single n (x i)
  have hind : iIndepFun (fun i (U : ι → ℝ) => f i (U i)) (Measure.pi μ) :=
    iIndepFun_pi (fun i => (hfm i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    (fun i => (hfm i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl; intro i _
  rw [(measurePreserving_eval μ i).lintegral_comp (hfm i)]
  by_cases h : i = i₀
  · simp [f, h]
  · simp only [f, h, if_false]; rw [spm_singleton]

lemma le_tv {X : Type*} [MeasurableSpace X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (A : Set X) (hA : MeasurableSet A) :
    |(P A).toReal - (Q A).toReal| ≤ MarkovChainCLT.tvDist P Q := by
  unfold MarkovChainCLT.tvDist
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro r ⟨B, -, rfl⟩
    have h1 : (P B).toReal ≤ 1 := by
      have := prob_le_one (μ := P) (s := B); exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    have h2 : (Q B).toReal ≤ 1 := by
      have := prob_le_one (μ := Q) (s := B); exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := P B), ENNReal.toReal_nonneg (a := Q B)]
  · exact ⟨A, hA, rfl⟩

lemma tv_le {X : Type*} [MeasurableSpace X] (P Q : Measure X) (t : ℝ)
    (h : ∀ A, MeasurableSet A → |(P A).toReal - (Q A).toReal| ≤ t) :
    MarkovChainCLT.tvDist P Q ≤ t := by
  unfold MarkovChainCLT.tvDist
  apply csSup_le
  · exact ⟨|(P ∅).toReal - (Q ∅).toReal|, ∅, MeasurableSet.empty, rfl⟩
  · rintro r ⟨B, hB, rfl⟩; exact h B hB

section moments
variable {ι : Type} [Fintype ι] (μ : ι → Measure ℝ)
  [hP : ∀ i, IsProbabilityMeasure (μ i)]

lemma coord_map (i : ι) : Measure.map (fun U : ι → ℝ => U i) (Measure.pi μ) = μ i :=
  (measurePreserving_eval μ i).map_eq

lemma coord_integral (i : ι) (g : ℝ → ℝ) (hg : Measurable g) :
    ∫ U, g (U i) ∂(Measure.pi μ) = ∫ u, g u ∂(μ i) := by
  rw [← coord_map μ i, integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable]

lemma coord_memLp (i : ι) (h : Integrable (fun u : ℝ => u^2) (μ i)) :
    MemLp (fun U : ι → ℝ => U i) 2 (Measure.pi μ) := by
  rw [memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable]
  have := (measurePreserving_eval μ i).integrable_comp (g := fun u : ℝ => u^2)
    (by fun_prop)
  exact this.2 h

lemma sum_stats (T : Finset ι) (hL2 : ∀ i ∈ T, Integrable (fun u : ℝ => u^2) (μ i)) :
    MemLp (fun U : ι → ℝ => ∑ i ∈ T, U i) 2 (Measure.pi μ) ∧
    ∫ U, (∑ i ∈ T, U i) ∂(Measure.pi μ) = ∑ i ∈ T, ∫ u, u ∂(μ i) ∧
    variance (fun U : ι → ℝ => ∑ i ∈ T, U i) (Measure.pi μ) =
      ∑ i ∈ T, ∫ u, (u - ∫ v, v ∂(μ i))^2 ∂(μ i) := by
  have hm : ∀ i ∈ T, MemLp (fun U : ι → ℝ => U i) 2 (Measure.pi μ) :=
    fun i hi => coord_memLp μ i (hL2 i hi)
  have hfun : (fun U : ι → ℝ => ∑ i ∈ T, U i) = ∑ i ∈ T, (fun U : ι → ℝ => U i) := by
    funext U; simp [Finset.sum_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]; exact memLp_finset_sum' T hm
  · rw [integral_finset_sum T (fun i hi => (hm i hi).integrable one_le_two)]
    apply Finset.sum_congr rfl; intro i _
    exact coord_integral μ i id measurable_id
  · rw [hfun, IndepFun.variance_sum hm]
    · apply Finset.sum_congr rfl; intro i _
      rw [variance_eq_integral (measurable_pi_apply i).aemeasurable]
      have := coord_integral μ i id measurable_id
      simp only [id] at this
      rw [this]
      exact coord_integral μ i (fun u => (u - ∫ v, v ∂(μ i))^2) (by fun_prop)
    · intro i _ j _ hij
      exact (iIndepFun_pi (X := fun i (u : ℝ) => u) (fun i => aemeasurable_id)).indepFun hij

end moments

lemma abs_dev_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) :
    ∫ ω, |X ω - ∫ w, X w ∂P| ∂P ≤ Real.sqrt (variance X P) := by
  set m := ∫ w, X w ∂P
  have hY : MemLp (fun ω => |X ω - m|) 2 P := (hX.sub (memLp_const m)).abs
  have h1 := variance_eq_sub hY
  have h2 := variance_nonneg (fun ω => |X ω - m|) P
  have h3 : P[(fun ω => |X ω - m|)^2] = variance X P := by
    rw [variance_eq_integral hX.aemeasurable]
    congr 1; funext ω; simp only [Pi.pow_apply, sq_abs, m]
  rw [h3] at h1
  have h0 : 0 ≤ ∫ ω, |X ω - m| ∂P := integral_nonneg (fun _ => abs_nonneg _)
  apply Real.le_sqrt_of_sq_le
  linarith

lemma pe_prob {ι : Type} [Fintype ι] (n : ℝ) (p : ι → ℝ) :
    IsProbabilityMeasure (poissonExperiment n p) := by
  unfold poissonExperiment; infer_instance

lemma sqrt_diff (x y : ℝ) (hy : 0 < y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x - y| / Real.sqrt y := by
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  rw [le_div_iff₀ hsy]
  rcases le_or_gt 0 x with hx | hx
  · have hsx := Real.sqrt_nonneg x
    have e : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
      have := Real.sq_sqrt hx; have := Real.sq_sqrt hy.le; nlinarith
    rw [← e, abs_mul, abs_of_pos (by positivity : 0 < Real.sqrt x + Real.sqrt y)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  · rw [Real.sqrt_eq_zero_of_nonpos hx.le, zero_sub, abs_neg, abs_of_pos hsy,
      abs_of_neg (by linarith : x - y < 0)]
    have := Real.mul_self_sqrt hy.le
    nlinarith

lemma cond_ineq (x y g : ℝ) (hg : 0 < g) (hx0 : 0 ≤ x) (hxg : x ≤ g) (hy0 : 0 ≤ y)
    (hy : y ≤ 1 - g) : |g⁻¹ * x - (x + y)| ≤ 1 - g := by
  have h1 : g⁻¹ * x - x = x * (1 - g) / g := by field_simp
  have h2 : x * (1 - g) / g ≤ 1 - g := by
    rw [div_le_iff₀ hg]; nlinarith
  have h3 : 0 ≤ x * (1 - g) / g := by
    apply div_nonneg _ hg.le; nlinarith
  rw [abs_le]; constructor <;> linarith

lemma good_point {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (i₀ : ι)
    (hq : ProbabilityVector q) (U : ι → ℝ) (hU : ∀ i, i ≠ i₀ → 0 ≤ U i)
    (hS : ∑ i ∈ Finset.univ.erase i₀, U i ≤ 1)
    (hE : ε < ∑ i ∈ Finset.univ.erase i₀, max (U i - q i) 0) :
    let p : ι → ℝ := fun i => if i = i₀ then 1 - ∑ k ∈ Finset.univ.erase i₀, U k else U i
    ProbabilityVector p ∧ ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q := by
  intro p
  have hpT : ∀ i ∈ Finset.univ.erase i₀, p i = U i := by
    intro i hi; simp [p, Finset.ne_of_mem_erase hi]
  have hpv : ProbabilityVector p := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases h : i = i₀
      · simp only [p, if_pos h]; linarith
      · simp only [p, if_neg h]; exact hU i h
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Finset.sum_congr rfl hpT]
      simp [p]
  refine ⟨hpv, ?_⟩
  have h7 := (eq_7_tv_branches p q i₀ hpv hq).1
  rw [h7]
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  rwa [Finset.sum_congr rfl (fun i hi => by rw [hpT i hi])]

end HEADNorm

open HEADNorm in
set_option maxHeartbeats 2000000 in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (ε n : ℝ) (i₀ : ι) (μ : ι → Measure ℝ)
    (hq : ProbabilityVector q) (hn : 0 < n)
    (hμ₀ : μ i₀ = Measure.dirac 0)
    (hμ : ∀ i, i ≠ i₀ → NonnegativeSecondMomentLaw (μ i)) (a b c : ℝ) :
    let β := ∑ i ∈ Finset.univ.erase i₀, scalarMean (μ i)
    let V := ∑ i ∈ Finset.univ.erase i₀, scalarVariance (μ i)
    let r : ι → ℝ := fun i => if i = i₀ then 1 - β else scalarMean (μ i)
    β < 1 →
    (Measure.pi μ {U | ∑ i ∈ Finset.univ.erase i₀, max (U i - q i) 0 ≤ ε}).toReal ≤ a →
    a + V/(1-β)^2 < 1 →
    MarkovChainCLT.tvDist
      (Measure.pi (fun i => if i = i₀ then poissonMeasure (Real.toNNReal (n*(1-β)))
        else scalarPoissonMixture n (μ i))) (poissonExperiment n r) ≤ b →
    MarkovChainCLT.tvDist (poissonExperiment n r) (poissonExperiment n q) ≤ c →
    ∃ π : Measure (ι → ℝ), NormalizedPrior π ∧
      (∀ᵐ p ∂π, ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q) ∧
      MarkovChainCLT.tvDist (poissonMixture n π) (poissonExperiment n q) ≤
        a + V/(1-β)^2 + Real.sqrt (n*V/(1-β)) + b + c := by
  intro β V r hβ1 hmarg hsmall hb hc
  haveI hP : ∀ i, IsProbabilityMeasure (μ i) := fun i => by
    by_cases h : i = i₀
    · rw [h, hμ₀]; infer_instance
    · exact (hμ i h).1
  set P := Measure.pi μ with hPdef
  set T := Finset.univ.erase i₀ with hT
  set S : (ι → ℝ) → ℝ := fun U => ∑ i ∈ T, U i with hSdef
  set E : (ι → ℝ) → ℝ := fun U => ∑ i ∈ T, max (U i - q i) 0 with hEdef
  set pm : (ι → ℝ) → (ι → ℝ) := fun U i => if i = i₀ then 1 - S U else U i with hpmdef
  set pm1 : (ι → ℝ) → (ι → ℝ) := fun U i => if i = i₀ then 1 - β else U i with hpm1def
  set G : Set (ι → ℝ) := {U | S U ≤ 1 ∧ ε < E U} with hGdef
  obtain ⟨hSL2, hSmean, hSvar⟩ := sum_stats μ T (fun i hi => (hμ i (Finset.ne_of_mem_erase hi)).2.2)
  have hSmean' : ∫ U, S U ∂P = β := hSmean
  have hSvar' : variance S P = V := hSvar
  have hSm : Measurable S := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hEm : Measurable E := Finset.measurable_sum _ (fun i _ =>
    ((measurable_pi_apply i).sub measurable_const).max measurable_const)
  have hpm : Measurable pm := by
    apply measurable_pi_lambda; intro i
    by_cases h : i = i₀
    · simp only [pm, h, if_true]; exact measurable_const.sub hSm
    · simp only [pm, h, if_false]; exact measurable_pi_apply i
  have hpm1 : Measurable pm1 := by
    apply measurable_pi_lambda; intro i
    by_cases h : i = i₀
    · simp only [pm1, h, if_true]; exact measurable_const
    · simp only [pm1, h, if_false]; exact measurable_pi_apply i
  have hG : MeasurableSet G :=
    (measurableSet_le hSm measurable_const).inter (measurableSet_lt measurable_const hEm)
  have h1β : 0 < 1 - β := by linarith
  -- bad event
  have hGc : (P Gᶜ).toReal ≤ a + V/(1-β)^2 := by
    have hsub : Gᶜ ⊆ {U | 1 - β ≤ |S U - ∫ W, S W ∂P|} ∪ {U | E U ≤ ε} := by
      intro U hU
      simp only [G, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le, not_lt] at hU
      rcases hU with h | h
      · left; simp only [Set.mem_setOf_eq, hSmean']
        rw [abs_of_pos (by linarith)]; linarith
      · right; exact h
    have hcheb := meas_ge_le_variance_div_sq hSL2 h1β
    rw [hSvar'] at hcheb
    calc (P Gᶜ).toReal ≤ (P ({U | 1 - β ≤ |S U - ∫ W, S W ∂P|} ∪ {U | E U ≤ ε})).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ (P {U | 1 - β ≤ |S U - ∫ W, S W ∂P|}).toReal + (P {U | E U ≤ ε}).toReal :=
          measureReal_union_le _ _
      _ ≤ V/(1-β)^2 + a := by
          gcongr
          · exact ENNReal.toReal_le_of_le_ofReal
              (div_nonneg (hSvar' ▸ variance_nonneg S P) (sq_nonneg _)) hcheb
      _ = a + V/(1-β)^2 := by ring
  set g := (P G).toReal with hg
  have hgc : (P Gᶜ).toReal = 1 - g := by
    rw [prob_compl_eq_one_sub hG, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
    simp [g]
  have hg0 : 0 < g := by linarith
  have hPG0 : P G ≠ 0 := by
    intro h; rw [hg, h] at hg0; simp at hg0
  set π : Measure (ι → ℝ) := (P G)⁻¹ • (P.restrict G).map pm with hπdef
  have hπprob : IsProbabilityMeasure π := by
    constructor
    rw [hπdef, Measure.smul_apply, Measure.map_apply hpm MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hPG0 (measure_ne_top _ _)]
  -- support
  have hnn : ∀ᵐ U ∂P, ∀ i, i ≠ i₀ → 0 ≤ U i := by
    rw [ae_all_iff]; intro i
    by_cases h : i = i₀
    · exact Filter.Eventually.of_forall (fun U hi => absurd h hi)
    · have := (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hμ i h).2.1
      filter_upwards [this] with U hU _ using hU
  set Good : Set (ι → ℝ) := {p | ProbabilityVector p ∧
    ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q} with hGood
  have hGoodm : MeasurableSet Good := by
    have h1 : MeasurableSet {p : ι → ℝ | ProbabilityVector p} :=
      (isClosed_stdSimplex ℝ ι).measurableSet
    have h2 : MeasurableSet {p : ι → ℝ | ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q} := by
      apply measurableSet_lt measurable_const
      unfold FoundationsRL.GeneralDM.totalVariationDiscrete
      exact measurable_const.mul (Finset.measurable_sum _ (fun i _ =>
        ((measurable_pi_apply i).sub measurable_const).abs))
    exact h1.inter h2
  have hsupp : ∀ᵐ p ∂π, p ∈ Good := by
    rw [hπdef]
    apply Measure.ae_smul_measure
    refine (ae_map_iff (p := fun y => y ∈ Good) hpm.aemeasurable hGoodm).2 ?_
    filter_upwards [ae_restrict_mem hG, ae_restrict_of_ae hnn] with U hUG hU
    exact good_point q ε i₀ hq U hU hUG.1 hUG.2
  refine ⟨π, ⟨hπprob, hsupp.mono (fun p hp => hp.1)⟩, hsupp.mono (fun p hp => hp.2), ?_⟩
  -- total variation
  haveI : ∀ i, IsProbabilityMeasure (if i = i₀ then poissonMeasure (Real.toNNReal (n*(1-β)))
      else scalarPoissonMixture n (μ i)) := fun i => by
    split_ifs
    · infer_instance
    · exact spm_prob n (μ i)
  haveI : ∀ p : ι → ℝ, IsProbabilityMeasure (poissonExperiment n p) := fun p => pe_prob n p
  have hmixprob : IsProbabilityMeasure (poissonMixture n π) := by
    constructor; rw [mix_apply]; simp
  apply tv_le
  intro A hA
  set k : (ι → ℝ) → ℝ := fun U => (poissonExperiment n (pm U) A).toReal with hk
  set k1 : (ι → ℝ) → ℝ := fun U => (poissonExperiment n (pm1 U) A).toReal with hk1
  have hkm : Measurable k := ENNReal.measurable_toReal.comp ((measurable_pe n A).comp hpm)
  have hk1m : Measurable k1 := ENNReal.measurable_toReal.comp ((measurable_pe n A).comp hpm1)
  have hk01 : ∀ U, 0 ≤ k U ∧ k U ≤ 1 := fun U =>
    ⟨ENNReal.toReal_nonneg, by
      simp only [k]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩
  have hk1_01 : ∀ U, 0 ≤ k1 U ∧ k1 U ≤ 1 := fun U =>
    ⟨ENNReal.toReal_nonneg, by
      simp only [k1]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩
  have hkint : Integrable k P :=
    Integrable.of_bound hkm.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun U => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hk01 U).1]; exact (hk01 U).2))
  have hk1int : Integrable k1 P :=
    Integrable.of_bound hk1m.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun U => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hk1_01 U).1]; exact (hk1_01 U).2))
  -- the conditioned mixture
  have hXG : (poissonMixture n π A).toReal = g⁻¹ * ∫ U in G, k U ∂P := by
    rw [mix_apply, hπdef, lintegral_smul_measure, lintegral_map (measurable_pe n A) hpm,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ← hg]
    congr 1
    exact (integral_toReal (μ := P.restrict G) (f := fun U => poissonExperiment n (pm U) A)
      ((measurable_pe n A).comp hpm).aemeasurable
      (Filter.Eventually.of_forall (fun U => measure_lt_top _ _))).symm
  -- the independent-head mixture
  have hX1 : (Measure.pi (fun i => if i = i₀ then poissonMeasure (Real.toNNReal (n*(1-β)))
        else scalarPoissonMixture n (μ i)) A).toReal = ∫ U, k1 U ∂P := by
    rw [← mix1_apply n (1-β) i₀ μ A]
    exact (integral_toReal (μ := P) (f := fun U => poissonExperiment n (pm1 U) A)
      ((measurable_pe n A).comp hpm1).aemeasurable
      (Filter.Eventually.of_forall (fun U => measure_lt_top _ _))).symm
  -- pointwise head comparison
  have hpt : ∀ U, |k U - k1 U| ≤ Real.sqrt n / Real.sqrt (1-β) * |S U - β| := by
    intro U
    refine le_trans (le_tv _ _ A hA) (le_trans (head_poisson_hellinger n hn.le (pm U) (pm1 U)) ?_)
    have hsum : ∑ i, (Real.sqrt (pm U i) - Real.sqrt (pm1 U i))^2 =
        (Real.sqrt (1 - S U) - Real.sqrt (1-β))^2 := by
      rw [Finset.sum_eq_single i₀]
      · simp [pm, pm1]
      · intro i _ hi; simp [pm, pm1, hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum, Real.sqrt_mul hn.le, Real.sqrt_sq_eq_abs]
    have := sqrt_diff (1 - S U) (1 - β) h1β
    rw [show (1 - S U) - (1 - β) = -(S U - β) by ring, abs_neg] at this
    calc Real.sqrt n * |Real.sqrt (1 - S U) - Real.sqrt (1 - β)|
        ≤ Real.sqrt n * (|S U - β| / Real.sqrt (1-β)) := by gcongr
      _ = Real.sqrt n / Real.sqrt (1 - β) * |S U - β| := by ring
  have hdevint : Integrable (fun U => |S U - β|) P := by
    have := (hSL2.integrable one_le_two).sub (integrable_const β)
    exact this.abs
  have hdiff : |∫ U, k U ∂P - ∫ U, k1 U ∂P| ≤ Real.sqrt (n*V/(1-β)) := by
    rw [← integral_sub hkint hk1int]
    refine le_trans (abs_integral_le_integral_abs) ?_
    refine le_trans (integral_mono (hkint.sub hk1int).abs (hdevint.const_mul _) hpt) ?_
    rw [integral_const_mul]
    have hdev := abs_dev_le P S hSL2
    rw [hSmean', hSvar'] at hdev
    calc Real.sqrt n / Real.sqrt (1-β) * ∫ U, |S U - β| ∂P
        ≤ Real.sqrt n / Real.sqrt (1-β) * Real.sqrt V := by gcongr
      _ = Real.sqrt (n*V/(1-β)) := by
          rw [Real.sqrt_div' _ h1β.le, Real.sqrt_mul hn.le]; ring
  -- conditioning
  have hcond : |g⁻¹ * ∫ U in G, k U ∂P - ∫ U, k U ∂P| ≤ 1 - g := by
    rw [← integral_add_compl hG hkint]
    apply cond_ineq _ _ g hg0
    · exact setIntegral_nonneg hG (fun U _ => (hk01 U).1)
    · calc ∫ U in G, k U ∂P ≤ ∫ U in G, (1:ℝ) ∂P :=
            setIntegral_mono hkint.integrableOn (integrable_const 1).integrableOn (fun U => (hk01 U).2)
        _ = g := by simp [g, measureReal_def]
    · exact setIntegral_nonneg hG.compl (fun U _ => (hk01 U).1)
    · calc ∫ U in Gᶜ, k U ∂P ≤ ∫ U in Gᶜ, (1:ℝ) ∂P :=
            setIntegral_mono hkint.integrableOn (integrable_const 1).integrableOn (fun U => (hk01 U).2)
        _ = 1 - g := by rw [← hgc]; simp [measureReal_def]
  have hb' := le_trans (le_tv _ _ A hA) hb
  have hc' := le_trans (le_tv _ _ A hA) hc
  rw [hX1] at hb'
  rw [hXG]
  have := abs_sub_le (g⁻¹ * ∫ U in G, k U ∂P) (∫ U, k U ∂P) ((poissonExperiment n q A).toReal)
  have := abs_sub_le (∫ U, k U ∂P) (∫ U, k1 U ∂P) ((poissonExperiment n q A).toReal)
  have := abs_sub_le (∫ U, k1 U ∂P) ((poissonExperiment n r A).toReal)
    ((poissonExperiment n q A).toReal)
  linarith
