-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:51:36.974772+00:00
-- url     : https://prove2.me/submissions/c1492246-2b6b-412c-8f57-fcea827db69f

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
import Theorems.hex_50.hex_01.Thm_ConsumerMenuComplexity_Independent_lemma_5_3
import Theorems.hex_96.hex_89.Thm_ConsumerMenuComplexity_Independent_supply_item_one_density
import Theorems.hex_33.hex_fc.Thm_ConsumerMenuComplexity_Independent_supply_item_two_uniform
import Theorems.hex_71.hex_9f.Thm_ConsumerMenuComplexity_Independent_expectedUtility_finite
open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace ConsumerMenuComplexity.Independent
namespace L52Aux
open Basics

lemma validMenu_project {S : Set Option} (hS : ValidMenu S) : ValidMenu (projectMenu S) := by
  refine ⟨⟨nullOption, hS.1, Or.inl ?_⟩, ?_⟩
  · simp [nullOption, option]
  · rintro o ⟨a, ha, rfl | rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hS.2 a ha
      refine ⟨fun i => ?_, ?_, ?_⟩
      · fin_cases i <;> simp [option, h1 0]
      · simp [option, (h1 0).2]
      · simpa [option] using h3
    · obtain ⟨h1, h2, h3⟩ := hS.2 a ha
      refine ⟨fun i => ?_, ?_, ?_⟩
      · fin_cases i <;> simp [option, h1 1]
      · simp [option, (h1 1).2]
      · simpa [option] using h3

lemma onlySingle_project (S : Set Option) : OnlySingleItem (projectMenu S) := by
  rintro o ⟨a, -, rfl | rfl⟩
  · right; simp [option]
  · left; simp [option]

lemma measurable_option : Measurable (fun x : ℝ × ℝ × ℝ => option x.1 x.2.1 x.2.2) := by
  have h : Measurable (fun x : ℝ × ℝ × ℝ => (![x.1, x.2.1] : Fin 2 → ℝ)) := by
    refine measurable_pi_lambda _ (fun i => ?_)
    fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
  exact h.prodMk (measurable_snd.comp measurable_snd)

lemma measurable_projectedChoice {M : Mechanism} (hM : Admissible M) :
    Measurable (projectedChoice M) := by
  have ha : Measurable (fun v : TypeSpace => typeAt (v 0) 0) := by
    refine measurable_pi_lambda _ (fun i => ?_)
    fin_cases i
    · exact measurable_pi_apply 0
    · exact measurable_const
  have hb : Measurable (fun v : TypeSpace => typeAt 0 (v 1)) := by
    refine measurable_pi_lambda _ (fun i => ?_)
    fin_cases i
    · exact measurable_const
    · exact measurable_pi_apply 1
  have hu := measurable_utility hM
  have hs := hM.2.2.2.2.2.2
  have hset : MeasurableSet {v : TypeSpace | utility M (typeAt 0 (v 1)) ≤ utility M (typeAt (v 0) 0)} :=
    measurableSet_le (hu.comp hb) (hu.comp ha)
  unfold projectedChoice
  refine Measurable.ite hset ?_ ?_
  · have h1 : Measurable (fun v : TypeSpace =>
        (M.q (typeAt (v 0) 0) 0, (0:ℝ), M.s (typeAt (v 0) 0))) :=
      ((measurable_q hM 0).comp ha).prodMk (measurable_const.prodMk (hs.comp ha))
    exact measurable_option.comp h1
  · have h1 : Measurable (fun v : TypeSpace =>
        ((0:ℝ), M.q (typeAt 0 (v 1)) 1, M.s (typeAt 0 (v 1)))) :=
      measurable_const.prodMk (((measurable_q hM 1).comp hb).prodMk (hs.comp hb))
    exact measurable_option.comp h1

/-- Transfer of a product integral against `densityLaw f × D₂` to Lebesgue measure on `(0,∞)`. -/
lemma transfer (f : ℝ → ℝ) (hf : IsDensity f) (D₂ : Measure ℝ≥0) [IsProbabilityMeasure D₂]
    (h : ℝ≥0 × ℝ≥0 → ℝ) (hh : Measurable h) :
    ∫ p, h p ∂((densityLaw f).prod D₂) =
      ∫ q, f q.1 * h (q.1.toNNReal, q.2) ∂((volume.restrict (Set.Ioi (0:ℝ))).prod D₂) := by
  have : IsFiniteMeasure (volume.withDensity (fun v => ENNReal.ofReal (f v))) := by
    constructor; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hf.2.2.2]
    exact ENNReal.one_lt_top
  have e1 : (densityLaw f).prod D₂ =
      ((volume.withDensity (fun v => ENNReal.ofReal (f v))).prod D₂).map
        (Prod.map Real.toNNReal id) := by
    unfold densityLaw
    conv_lhs => rw [← Measure.map_id (μ := D₂)]
    rw [Measure.map_prod_map _ _ measurable_real_toNNReal measurable_id]
  rw [e1, integral_map (measurable_real_toNNReal.prodMap measurable_id).aemeasurable
    hh.aestronglyMeasurable]
  rw [prod_withDensity_left hf.1.ennreal_ofReal]
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun z : ℝ × ℝ≥0 => ENNReal.ofReal (f z.1))
    (hf.1.ennreal_ofReal.comp measurable_fst)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hf.2.1 _), Prod.map, id]
  have hr : (volume.restrict (Set.Ioi (0:ℝ))).prod D₂ =
      ((volume : Measure ℝ).prod D₂).restrict (Set.Ioi 0 ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hr, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro q hq
  have : q.1 ≤ 0 := by
    by_contra hc; exact hq ⟨lt_of_not_ge hc, Set.mem_univ _⟩
  simp [hf.2.2.1 _ this]

/-- `f` is differentiable at almost every positive point, so `f + f' ≤ 0` a.e. on `(0,∞)`. -/
lemma ae_F2 (f : ℝ → ℝ) (hF1 : F1 f) (hF2 : F2 f) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))), f t + deriv f t ≤ 0 := by
  obtain ⟨K, hKfin, hKC⟩ := hF1.2.1
  have hcount : (K ∩ Set.Ioi 0).Countable := by
    have : K ∩ Set.Ioi 0 ⊆ ⋃ n : ℕ, K ∩ Set.Icc (1 / ((n:ℝ) + 1)) ((n:ℝ) + 1) := by
      intro t ⟨htK, ht⟩
      simp only [Set.mem_Ioi] at ht
      obtain ⟨n, hn⟩ := exists_nat_gt (max t (1 / t))
      refine Set.mem_iUnion.2 ⟨n, htK, ?_, ?_⟩
      · have h1 : 1 / t < n + 1 := by linarith [le_max_right t (1/t)]
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ ht] at h1; linarith
      · linarith [le_max_left t (1/t)]
    exact Set.Countable.mono this (Set.countable_iUnion fun n =>
      (hKfin _ _ (by positivity)).countable)
  have hnull : volume (K ∩ Set.Ioi 0) = 0 := hcount.measure_zero _
  rw [ae_restrict_iff' measurableSet_Ioi]
  have : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ K ∩ Set.Ioi 0 := by
    rw [ae_iff]; refine measure_mono_null (fun t ht => ?_) hnull; simpa using ht
  filter_upwards [this] with t ht htpos
  have htK : t ∉ K := fun h => ht ⟨h, htpos⟩
  apply hF2 t htpos
  have hfin := hKfin (t / 2) (2 * t) (by simp only [Set.mem_Ioi] at htpos; positivity)
  have hmem : Set.Ioo (t / 2) (2 * t) \ (K ∩ Set.Icc (t / 2) (2 * t)) ∈ 𝓝 t := by
    apply IsOpen.mem_nhds (isOpen_Ioo.sdiff hfin.isClosed)
    simp only [Set.mem_Ioi] at htpos
    exact ⟨⟨by linarith, by linarith⟩, fun h => htK h.1⟩
  have hsub : Set.Ioo (t / 2) (2 * t) \ (K ∩ Set.Icc (t / 2) (2 * t)) ⊆ Set.Ioi 0 \ K := by
    intro x ⟨hx, hxK⟩
    simp only [Set.mem_Ioi] at htpos
    refine ⟨show 0 < x by linarith [hx.1], fun h => hxK ⟨h, hx.1.le, hx.2.le⟩⟩
  exact ((hKC.differentiableOn (by norm_num)) t ⟨htpos, htK⟩).differentiableAt
    (Filter.mem_of_superset hmem hsub)

lemma integrable_coe_uniform : Integrable (fun v : ℝ≥0 => (v : ℝ)) uniformLaw := by
  haveI := uniformLaw_isProb
  unfold uniformLaw
  rw [integrable_map_measure (by fun_prop) measurable_real_toNNReal.aemeasurable]
  refine Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall (fun t ht => ?_)
  simp only [Function.comp_apply, Real.coe_toNNReal', Real.norm_eq_abs]
  rw [abs_of_nonneg (le_max_right _ _), max_le_iff]
  exact ⟨ht.2.le, zero_le_one⟩

end L52Aux
end ConsumerMenuComplexity.Independent

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.Basics
  ConsumerMenuComplexity.Independent.L52Aux

theorem solution (f : ℝ → ℝ) (hf : IsDensity f) (hF1 : F1 f) (hF2 : F2 f)
    (c : ℝ) (hc : 0 < c ∧ c < 1) (M : Mechanism) (hM : Admissible M) :
    Admissible (projected M) ∧
    Selects (projectMenu (offered M)) (projected M) ∧
    OnlySingleItem (projectMenu (offered M)) ∧
    lagrangian (productLaw (densityLaw f) uniformLaw) ![1, c] M ≤
      lagrangian (productLaw (densityLaw f) uniformLaw) ![1, c] (projected M) ∧
    (∀ i, supply (productLaw (densityLaw f) uniformLaw) (projected M) i ≤
      supply (productLaw (densityLaw f) uniformLaw) M i) := by
  obtain ⟨hVo, hSo⟩ := selects_offered hM
  obtain ⟨hSel, hmax, hax0, hax1⟩ := lemma_5_3 (offered M) M hVo hSo
  have hPC := measurable_projectedChoice hM
  have hA' : Admissible (projected M) :=
    admissible_of_selects (validMenu_project hVo) hSel (measurable_fst.comp hPC)
      (measurable_snd.comp hPC)
  refine ⟨hA', hSel, onlySingle_project _, ?_⟩
  set M' := projected M with hM'
  -- pointwise facts
  have hw : ∀ a b : ℝ≥0, utility M' (typeAt a b) ≤ utility M (typeAt a b) := by
    intro a b
    rw [hmax]
    simp only [typeAt_zero, typeAt_one]
    exact max_le (utility_mono1 hM a zero_le) (utility_mono0 hM b zero_le)
  set D₁ := densityLaw f with hD₁
  haveI : IsProbabilityMeasure D₁ := densityLaw_isProb f hf
  haveI : IsProbabilityMeasure uniformLaw := uniformLaw_isProb
  have hm1 : Integrable (fun v : ℝ≥0 => (v : ℝ)) D₁ := hF1.2.2.2.2
  have hm2 := integrable_coe_uniform
  obtain ⟨iM, eM, -⟩ := expectedUtility_finite D₁ uniformLaw hm1 hm2 M hM
  obtain ⟨iM', eM', -⟩ := expectedUtility_finite D₁ uniformLaw hm1 hm2 M' hA'
  obtain ⟨i0M, e0M⟩ := supply_item_one_density f hf hF1 hF2 uniformLaw M hM
  obtain ⟨i0M', e0M'⟩ := supply_item_one_density f hf hF1 hF2 uniformLaw M' hA'
  obtain ⟨i1M, e1M⟩ := supply_item_two_uniform D₁ M hM
  obtain ⟨i1M', e1M'⟩ := supply_item_two_uniform D₁ M' hA'
  set ν := (volume.restrict (Set.Ioi (0:ℝ))).prod uniformLaw with hν
  have hae := ae_F2 f hF1 hF2
  have haeP : ∀ᵐ q ∂ν, f q.1 + deriv f q.1 ≤ 0 :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae
  -- the item-1 supply difference
  set G : ℝ × ℝ≥0 → ℝ := fun q => -deriv f q.1 *
    (utility M (typeAt q.1.toNNReal q.2) - utility M' (typeAt q.1.toNNReal q.2)) with hG
  have hGeq : (fun q : ℝ × ℝ≥0 => -deriv f q.1 *
        (utility M (typeAt q.1.toNNReal q.2) - utility M (typeAt 0 q.2)) -
        -deriv f q.1 * (utility M' (typeAt q.1.toNNReal q.2) - utility M' (typeAt 0 q.2))) = G := by
    funext q; simp only [hG]; rw [hax1 q.2]; ring
  have hGi : Integrable G ν := by rw [← hGeq]; exact i0M.sub i0M'
  have hS0 : supply (productLaw D₁ uniformLaw) M 0 - supply (productLaw D₁ uniformLaw) M' 0 =
      ∫ q, G q ∂ν := by
    rw [e0M, e0M', ← integral_sub i0M i0M', hGeq]
  have hGnn : 0 ≤ᵐ[ν] G := by
    filter_upwards [haeP] with q hq
    have h1 := hf.2.1 q.1
    have h2 := hw q.1.toNNReal q.2
    simp only [hG, Pi.zero_apply]
    exact mul_nonneg (by linarith) (by linarith)
  -- the item-2 supply difference
  have hS1 : 0 ≤ supply (productLaw D₁ uniformLaw) M 1 - supply (productLaw D₁ uniformLaw) M' 1 := by
    rw [e1M, e1M', ← integral_sub i1M i1M']
    apply integral_nonneg
    intro a
    have h1 := hw a 1
    have h2 := hax0 a
    show 0 ≤ (utility M (typeAt a 1) - utility M (typeAt a 0)) -
      (utility M' (typeAt a 1) - utility M' (typeAt a 0))
    linarith
  -- the utility difference
  have hwm : Measurable (fun p : ℝ≥0 × ℝ≥0 =>
      utility M (typeAt p.1 p.2) - utility M' (typeAt p.1 p.2)) :=
    ((measurable_utility hM).comp measurable_typeAt).sub
      ((measurable_utility hA').comp measurable_typeAt)
  have hE : (∫ p, utility M (typeAt p.1 p.2) ∂(D₁.prod uniformLaw)) -
      (∫ p, utility M' (typeAt p.1 p.2) ∂(D₁.prod uniformLaw)) ≤ ∫ q, G q ∂ν := by
    rw [← integral_sub iM iM', transfer f hf uniformLaw _ hwm]
    apply integral_mono_of_nonneg _ hGi
    · filter_upwards [haeP] with q hq
      have h1 := hf.2.1 q.1
      have h2 := hw q.1.toNNReal q.2
      simp only [hG]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · refine Eventually.of_forall (fun q => ?_)
      have h1 := hf.2.1 q.1
      have h2 := hw q.1.toNNReal q.2
      simp only [Pi.zero_apply]
      exact mul_nonneg h1 (by linarith)
  have hS0nn : 0 ≤ ∫ q, G q ∂ν := integral_nonneg_of_ae hGnn
  refine ⟨?_, ?_⟩
  · simp only [lagrangian]
    rw [eM, eM', ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
    nlinarith
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta]; linarith
    · simp only [Fin.mk_one]; linarith
