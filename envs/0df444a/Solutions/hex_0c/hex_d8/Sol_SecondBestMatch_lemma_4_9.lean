-- Prove2me | solution 1 for SecondBestMatch.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:36:38.005281+00:00
-- url     : https://prove2.me/submissions/adcd82c3-d080-4c81-b6b4-e64e4bbb4d71

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_c3.hex_7b.Def_MatchingGFT_TightE_Quantile
import Definitions.hex_69.hex_54.Def_MatchingGFT_TightE_Regions
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_63.hex_48.Def_SecondBestMatch_IsFiniteSupportMarket
import Definitions.hex_e0.hex_75.Def_SecondBestMatch_IsCardTieOrder
import Definitions.hex_47.hex_bc.Def_SecondBestMatch_qAlpha
import Definitions.hex_c1.hex_6e.Def_SecondBestMatch_retainProb
import Definitions.hex_5f.hex_fc.Def_SecondBestMatch_edgeProb
import Definitions.hex_04.hex_c4.Def_SecondBestMatch_edgeRankRegion
import Definitions.hex_01.hex_5d.Def_SecondBestMatch_contractRegion
import Definitions.hex_ef.hex_b5.Def_SecondBestMatch_betaExpect
import Definitions.hex_f9.hex_d2.Def_SecondBestMatch_ordGFT
import Definitions.hex_7d.hex_97.Def_SecondBestMatch_virtGFT
import Definitions.hex_e7.hex_9c.Def_SecondBestMatch_gCoeff
import Definitions.hex_34.hex_48.Def_SecondBestMatch_firstBestGFT
import Definitions.hex_37.hex_af.Def_SecondBestMatch_discVirtualValue
import Definitions.hex_2f.hex_b7.Def_SecondBestMatch_discVirtualCost
import Definitions.hex_64.hex_1e.Def_SecondBestMatch_LibFB
import Theorems.hex_ac.hex_11.Thm_SecondBestMatch_lemma_4_3
import Theorems.hex_79.hex_81.Thm_SecondBestMatch_edgeRankRegion_downSet
import Theorems.hex_a8.hex_5c.Thm_SecondBestMatch_qAlpha_marginal
import Theorems.hex_ce.hex_c9.Thm_SecondBestMatch_finiteSupport_ae_integrable

open MeasureTheory Set Filter Topology MatchingGFT.TightE

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SecondBestMatch.L49Aux

section OneD

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : Finset ℝ) (hs : μ (↑s : Set ℝ)ᶜ = 0)
include hs

theorem meas_eq_sum {T : Set ℝ} [DecidablePred (· ∈ T)] (hT : MeasurableSet T) :
    μ T = ∑ a ∈ s with a ∈ T, μ {a} := by
  have h1 : μ T = μ (T ∩ ↑s) := by
    apply le_antisymm
    · calc μ T ≤ μ (T ∩ ↑s) + μ (T \ ↑s) := by
            rw [← measure_inter_add_sdiff T s.measurableSet]
        _ ≤ μ (T ∩ ↑s) + μ (↑s : Set ℝ)ᶜ := by
            gcongr; intro x hx; exact hx.2
        _ = μ (T ∩ ↑s) := by rw [hs, add_zero]
    · exact measure_mono inter_subset_left
  rw [h1, sum_measure_singleton]
  congr 1; ext x; simp [and_comm]

theorem real_eq_sum {T : Set ℝ} [DecidablePred (· ∈ T)] (hT : MeasurableSet T) :
    μ.real T = ∑ a ∈ s with a ∈ T, μ.real {a} := by
  rw [measureReal_def, meas_eq_sum μ s hs hT, ENNReal.toReal_sum]
  · rfl
  · intro a _; exact measure_ne_top _ _

theorem eq_sum_dirac : μ = ∑ a ∈ s, μ {a} • Measure.dirac a := by
  classical
  ext T hT
  rw [meas_eq_sum μ s hs hT, Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hT, smul_eq_mul]
  by_cases ha : a ∈ T <;> simp [ha]

theorem integral_eq_sum (f : ℝ → ℝ) : ∫ x, f x ∂μ = ∑ a ∈ s, μ.real {a} * f a := by
  conv_lhs => rw [eq_sum_dirac μ s hs]
  have hint : ∀ a, Integrable f (Measure.dirac a) := by
    intro a
    refine (integrable_const (f a)).congr ?_
    rw [Filter.EventuallyEq, ae_dirac_eq]; simp
  rw [integral_finsetSum_measure (fun a _ => (hint a).smul_measure (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def]

theorem s_nonempty : s.Nonempty := by
  rcases s.eq_empty_or_nonempty with h | h
  · subst h; simp at hs
  · exact h

theorem sum_real_one : ∑ a ∈ s, μ.real {a} = 1 := by
  have := real_eq_sum μ s hs MeasurableSet.univ
  simp only [mem_univ, Finset.filter_true] at this
  rw [← this]; simp

end OneD

theorem bq_eq {μ : Measure ℝ} [IsFiniteMeasure μ] {v ρ : ℝ}
    (h : ρ ∈ Ioc (μ.real (Ioi v)) (μ.real (Ici v))) : buyerQuantile μ ρ = v := by
  unfold buyerQuantile
  have : {x : ℝ | ρ ≤ μ.real (Ici x)} = Iic v := by
    ext x; simp only [mem_ofPred_eq, mem_Iic]
    constructor
    · intro hx; by_contra hxv; push Not at hxv
      have : μ.real (Ici x) ≤ μ.real (Ioi v) := measureReal_mono (fun y hy => lt_of_lt_of_le hxv hy)
      linarith [h.1]
    · intro hx
      exact h.2.trans (measureReal_mono (Ici_subset_Ici.2 hx))
  rw [this, csSup_Iic]

theorem sq_eq {μ : Measure ℝ} [IsFiniteMeasure μ] {c σ : ℝ}
    (h : σ ∈ Ioc (μ.real (Iio c)) (μ.real (Iic c))) : sellerQuantile μ σ = c := by
  unfold sellerQuantile
  have : {x : ℝ | σ ≤ μ.real (Iic x)} = Ici c := by
    ext x; simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · intro hx; by_contra hxv; push Not at hxv
      have : μ.real (Iic x) ≤ μ.real (Iio c) := measureReal_mono (fun y hy => lt_of_le_of_lt hy hxv)
      linarith [h.1]
    · intro hx
      exact h.2.trans (measureReal_mono (Iic_subset_Iic.2 hx))
  rw [this, csInf_Ici]

section Exist

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : Finset ℝ) (hs : μ (↑s : Set ℝ)ᶜ = 0)
include hs

theorem bq_exists {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∃ v ∈ s, ρ ∈ Ioc (μ.real (Ioi v)) (μ.real (Ici v)) := by
  classical
  have hne := s_nonempty μ s hs
  set P := s.filter (fun a => ρ ≤ μ.real (Ici a)) with hP
  have hPne : P.Nonempty := by
    refine ⟨s.min' hne, Finset.mem_filter.2 ⟨Finset.min'_mem _ _, ?_⟩⟩
    rw [real_eq_sum μ s hs measurableSet_Ici]
    have : (s.filter (fun a => a ∈ Ici (s.min' hne))) = s := by
      ext a; simp only [Finset.mem_filter, mem_Ici, and_iff_left_iff_imp]
      exact fun ha => Finset.min'_le _ _ ha
    rw [this, sum_real_one μ s hs]; exact hρ.2.le
  set v := P.max' hPne
  have hvP : v ∈ P := Finset.max'_mem _ _
  rw [Finset.mem_filter] at hvP
  refine ⟨v, hvP.1, ?_, hvP.2⟩
  rw [real_eq_sum μ s hs measurableSet_Ioi]
  by_cases hU : (s.filter (fun a => a ∈ Ioi v)).Nonempty
  · set w := (s.filter (fun a => a ∈ Ioi v)).min' hU
    have hw : w ∈ s.filter (fun a => a ∈ Ioi v) := Finset.min'_mem _ _
    rw [Finset.mem_filter] at hw
    have heq : s.filter (fun a => a ∈ Ioi v) = s.filter (fun a => a ∈ Ici w) := by
      ext a; simp only [Finset.mem_filter, mem_Ioi, mem_Ici]
      constructor
      · rintro ⟨ha, hav⟩
        exact ⟨ha, Finset.min'_le _ _ (Finset.mem_filter.2 ⟨ha, hav⟩)⟩
      · rintro ⟨ha, hwa⟩; exact ⟨ha, lt_of_lt_of_le hw.2 hwa⟩
    rw [heq, ← real_eq_sum μ s hs measurableSet_Ici]
    by_contra hcon; push Not at hcon
    have : w ∈ P := Finset.mem_filter.2 ⟨hw.1, hcon⟩
    have := Finset.le_max' P w this
    exact absurd hw.2 (not_lt.2 this)
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    rw [hU, Finset.sum_empty]; exact hρ.1

theorem sq_exists {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    ∃ c ∈ s, σ ∈ Ioc (μ.real (Iio c)) (μ.real (Iic c)) := by
  classical
  have hne := s_nonempty μ s hs
  set P := s.filter (fun a => σ ≤ μ.real (Iic a)) with hP
  have hPne : P.Nonempty := by
    refine ⟨s.max' hne, Finset.mem_filter.2 ⟨Finset.max'_mem _ _, ?_⟩⟩
    rw [real_eq_sum μ s hs measurableSet_Iic]
    have : (s.filter (fun a => a ∈ Iic (s.max' hne))) = s := by
      ext a; simp only [Finset.mem_filter, mem_Iic, and_iff_left_iff_imp]
      exact fun ha => Finset.le_max' _ _ ha
    rw [this, sum_real_one μ s hs]; exact hσ.2.le
  set c := P.min' hPne
  have hcP : c ∈ P := Finset.min'_mem _ _
  rw [Finset.mem_filter] at hcP
  refine ⟨c, hcP.1, ?_, hcP.2⟩
  rw [real_eq_sum μ s hs measurableSet_Iio]
  by_cases hU : (s.filter (fun a => a ∈ Iio c)).Nonempty
  · set w := (s.filter (fun a => a ∈ Iio c)).max' hU
    have hw : w ∈ s.filter (fun a => a ∈ Iio c) := Finset.max'_mem _ _
    rw [Finset.mem_filter] at hw
    have heq : s.filter (fun a => a ∈ Iio c) = s.filter (fun a => a ∈ Iic w) := by
      ext a; simp only [Finset.mem_filter, mem_Iio, mem_Iic]
      constructor
      · rintro ⟨ha, hav⟩
        exact ⟨ha, Finset.le_max' _ _ (Finset.mem_filter.2 ⟨ha, hav⟩)⟩
      · rintro ⟨ha, hwa⟩; exact ⟨ha, lt_of_le_of_lt hwa hw.2⟩
    rw [heq, ← real_eq_sum μ s hs measurableSet_Iic]
    by_contra hcon; push Not at hcon
    have : w ∈ P := Finset.mem_filter.2 ⟨hw.1, hcon⟩
    have := Finset.min'_le P w this
    exact absurd hw.2 (not_lt.2 this)
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    rw [hU, Finset.sum_empty]; exact hσ.1

end Exist

theorem Ici_sub_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ] (v : ℝ) :
    μ.real (Ici v) - μ.real (Ioi v) = μ.real {v} := by
  rw [← Set.Ioi_insert, Set.insert_eq, measureReal_union (by simp) measurableSet_Ioi]; ring

theorem Iic_sub_Iio (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℝ) :
    μ.real (Iic c) - μ.real (Iio c) = μ.real {c} := by
  rw [← Set.Iio_insert, Set.insert_eq, measureReal_union (by simp) measurableSet_Iio]; ring


theorem real_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (T : Set ℝ) : μ.real T ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

section TwoD

variable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (s s' : Finset ℝ) (hs : μ (↑s : Set ℝ)ᶜ = 0) (hs' : ν (↑s' : Set ℝ)ᶜ = 0)

include hs hs' in
theorem B1 (k : ℝ → ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) :
    k (buyerQuantile μ p.1) (sellerQuantile ν p.2) =
      ∑ v ∈ s, ∑ c ∈ s', (Ioc (μ.real (Ioi v)) (μ.real (Ici v)) ×ˢ
        Ioc (ν.real (Iio c)) (ν.real (Iic c))).indicator (fun _ => k v c) p := by
  obtain ⟨v0, hv0, h0⟩ := bq_exists μ s hs hp.1
  obtain ⟨c0, hc0, h0'⟩ := sq_exists ν s' hs' hp.2
  rw [Finset.sum_eq_single v0, Finset.sum_eq_single c0]
  · rw [indicator_of_mem (show p ∈ _ ×ˢ _ from ⟨h0, h0'⟩), bq_eq h0, sq_eq h0']
  · intro c _ hc; rw [indicator_of_notMem]; rintro ⟨-, h2⟩
    exact hc ((sq_eq h2).symm.trans (sq_eq h0'))
  · intro h; exact absurd hc0 h
  · intro v _ hv; refine Finset.sum_eq_zero fun c _ => ?_; rw [indicator_of_notMem]
    rintro ⟨h1, -⟩; exact hv ((bq_eq h1).symm.trans (bq_eq h0))
  · intro h; exact absurd hv0 h

include hs hs' in
theorem B2 (k : ℝ → ℝ → ℝ) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (hEs : E ⊆ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) :
    ∫ p in E, k (buyerQuantile μ p.1) (sellerQuantile ν p.2) =
      ∑ v ∈ s, ∑ c ∈ s', k v c * (volume (E ∩ (Ioc (μ.real (Ioi v)) (μ.real (Ici v)) ×ˢ
        Ioc (ν.real (Iio c)) (ν.real (Iic c))))).toReal := by
  have hfin : volume E < ⊤ := lt_of_le_of_lt (measure_mono hEs)
    ((Metric.isBounded_Ioo (0:ℝ) 1).prod (Metric.isBounded_Ioo (0:ℝ) 1)).measure_lt_top
  have : IsFiniteMeasure (volume.restrict E) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  rw [setIntegral_congr_fun hE (fun p hp => B1 μ ν s s' hs hs' k (hEs hp))]
  rw [integral_finsetSum _ (fun v _ => integrable_finsetSum _ (fun c _ =>
    (integrable_const (k v c)).indicator (measurableSet_Ioc.prod measurableSet_Ioc)))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [integral_finsetSum _ (fun c _ =>
    (integrable_const (k v c)).indicator (measurableSet_Ioc.prod measurableSet_Ioc))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_indicator_const _ (measurableSet_Ioc.prod measurableSet_Ioc), measureReal_def,
    Measure.restrict_apply (measurableSet_Ioc.prod measurableSet_Ioc), smul_eq_mul, mul_comm,
    inter_comm]

end TwoD

theorem vol_Ioo_inter {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    volume (Ioo (0:ℝ) 1 ∩ Ioc a b) = ENNReal.ofReal (b - a) := by
  apply le_antisymm
  · rw [← Real.volume_Ioc]; exact measure_mono inter_subset_right
  · rw [← Real.volume_Ioo]; apply measure_mono; intro x hx
    exact ⟨⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩, hx.1, hx.2.le⟩

theorem vol_rect (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (v c : ℝ) :
    (volume ((Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) ∩ (Ioc (μ.real (Ioi v)) (μ.real (Ici v)) ×ˢ
      Ioc (ν.real (Iio c)) (ν.real (Iic c))))).toReal = μ.real {v} * ν.real {c} := by
  rw [prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod,
    vol_Ioo_inter measureReal_nonneg (real_le_one μ _),
    vol_Ioo_inter measureReal_nonneg (real_le_one ν _), Ici_sub_Ioi, Iic_sub_Iio,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal measureReal_nonneg,
    ENNReal.toReal_ofReal measureReal_nonneg]

theorem vol_rect_full (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (v c : ℝ) :
    volume (Ioc (μ.real (Ioi v)) (μ.real (Ici v)) ×ˢ Ioc (ν.real (Iio c)) (ν.real (Iic c))) =
      ENNReal.ofReal (μ.real {v}) * ENNReal.ofReal (ν.real {c}) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, Ici_sub_Ioi,
    Iic_sub_Iio]

section Contract

theorem contract_eq {α z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (D : Set (ℝ × ℝ)) :
    contractRegion α z D =
      (fun p : ℝ × ℝ => (p.1 / z ^ (α / (1 + α)), p.2 / (1 - z) ^ (α / (1 + α)))) ⁻¹' D := by
  have hθ : 0 < z ^ (α / (1 + α)) := Real.rpow_pos_of_pos hz.1 _
  have hη : 0 < (1 - z) ^ (α / (1 + α)) := Real.rpow_pos_of_pos (by linarith [hz.2]) _
  ext p; simp only [contractRegion, mem_image, mem_preimage]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have : (z ^ (α / (1 + α)) * q.1 / z ^ (α / (1 + α)),
        (1 - z) ^ (α / (1 + α)) * q.2 / (1 - z) ^ (α / (1 + α))) = q := by
      ext <;> field_simp
    rw [this]; exact hq
  · intro h; refine ⟨_, h, ?_⟩; ext <;> field_simp

theorem contract_sub {α z : ℝ} (hα : 0 < α) (hz : z ∈ Ioo (0:ℝ) 1) {D : Set (ℝ × ℝ)}
    (hD : IsRankDownSet D) : contractRegion α z D ⊆ D := by
  rintro _ ⟨q, hq, rfl⟩
  have hq' := hD.subset hq
  have hr : 0 ≤ α / (1 + α) := by positivity
  have hθ : 0 < z ^ (α / (1 + α)) := Real.rpow_pos_of_pos hz.1 _
  have hη : 0 < (1 - z) ^ (α / (1 + α)) := Real.rpow_pos_of_pos (by linarith [hz.2]) _
  have hθ1 : z ^ (α / (1 + α)) ≤ 1 := Real.rpow_le_one hz.1.le hz.2.le hr
  have hη1 : (1 - z) ^ (α / (1 + α)) ≤ 1 := Real.rpow_le_one (by linarith [hz.2]) (by linarith [hz.1]) hr
  exact hD.down q.1 q.2 _ _ hq (mul_pos hθ hq'.1.1) (mul_le_of_le_one_left hq'.1.1.le hθ1)
    (mul_pos hη hq'.2.1) (mul_le_of_le_one_left hq'.2.1.le hη1)

theorem contract_meas {α z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) :
    MeasurableSet (contractRegion α z D) := by
  rw [contract_eq hz D]; exact hD.preimage (by fun_prop)

theorem H_aemeas (α : ℝ) {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) {T : Set (ℝ × ℝ)}
    (hT : MeasurableSet T) :
    AEStronglyMeasurable (fun z => (volume (contractRegion α z D ∩ T)).toReal)
      (volume.restrict (Ioc (0:ℝ) 1)) := by
  let S : Set (ℝ × (ℝ × ℝ)) :=
    (fun x : ℝ × (ℝ × ℝ) => (x.2.1 / x.1 ^ (α / (1 + α)), x.2.2 / (1 - x.1) ^ (α / (1 + α)))) ⁻¹' D ∩
      {x | x.2 ∈ T}
  have hS : MeasurableSet S := (hD.preimage (by fun_prop)).inter (hT.preimage measurable_snd)
  have hm : Measurable fun z => (volume (Prod.mk z ⁻¹' S)).toReal :=
    (measurable_measure_prodMk_left hS).ennreal_toReal
  refine hm.aestronglyMeasurable.congr ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [Measure.ae_ne volume (1:ℝ)] with z hz1 hz
  have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨hz.1, lt_of_le_of_ne hz.2 hz1⟩
  rw [contract_eq hz' D]; rfl

theorem ii_H (α : ℝ) {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) {T : Set (ℝ × ℝ)}
    (hT : MeasurableSet T) (hTf : volume T ≠ ⊤) {d : ℝ → ℝ} (hd : IntervalIntegrable d volume 0 1) :
    IntervalIntegrable (fun z => (volume (contractRegion α z D ∩ T)).toReal * d z) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hd ⊢
  refine Integrable.bdd_mul (c := (volume T).toReal) hd (H_aemeas α hD hT)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hTf (measure_mono inter_subset_right)

end Contract

section Beta

theorem bE_congr {a b : ℝ} {f g : ℝ → ℝ} (h : ∀ z ∈ Ioo (0:ℝ) 1, f z = g z) :
    betaExpect a b f = betaExpect a b g := by
  unfold betaExpect
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (fun z hz => by simp only [h z hz])

theorem bE_zero {a b : ℝ} {f : ℝ → ℝ} (h : ∀ z ∈ Ioo (0:ℝ) 1, f z = 0) : betaExpect a b f = 0 := by
  rw [bE_congr (g := fun _ => 0) h]; simp [betaExpect]

theorem bE_sum {a : ℝ} {ι κ : Type*} (s : Finset ι) (s' : Finset κ) (w : ι → κ → ℝ)
    (H : ι → κ → ℝ → ℝ)
    (hH : ∀ i j, IntervalIntegrable (fun z => H i j z * (z ^ (a - 1) * (1 - z) ^ (a - 1) / betaFn a a))
      volume 0 1) :
    ∑ i ∈ s, ∑ j ∈ s', w i j * betaExpect a a (H i j) =
      betaExpect a a (fun z => ∑ i ∈ s, ∑ j ∈ s', w i j * H i j z) := by
  unfold betaExpect
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hH i j).const_mul (w i j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]
  · intro i _
    have h := IntervalIntegrable.sum s'
      (f := fun j z => w i j * (H i j z * (z ^ (a - 1) * (1 - z) ^ (a - 1) / betaFn a a)))
      (fun j _ => (hH i j).const_mul (w i j))
    rw [Finset.sum_fn] at h; exact h

end Beta

section Market

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

theorem uv_fst (t : Profile B S) (i : B) (j : S) (v c : ℝ) :
    (updateSeller (updateBuyer t i v) j c).1 i = v := by simp [updateSeller, updateBuyer]

theorem uv_snd (t : Profile B S) (i : B) (j : S) (v c : ℝ) :
    (updateSeller (updateBuyer t i v) j c).2 j = c := by simp [updateSeller, updateBuyer]

theorem erR_update (m : Market B S) (rank : Finset (B × S) → ℕ) (e : B × S) (t : Profile B S)
    (v c : ℝ) :
    edgeRankRegion m rank e (updateSeller (updateBuyer t e.1 v) e.2 c) = edgeRankRegion m rank e t := by
  unfold edgeRankRegion
  have : ∀ x y : ℝ, updateSeller (updateBuyer (updateSeller (updateBuyer t e.1 v) e.2 c) e.1 x) e.2 y =
      updateSeller (updateBuyer t e.1 x) e.2 y := by
    intro x y; simp [updateSeller, updateBuyer]
  simp only [this]

variable (m : Market B S) (rank : Finset (B × S) → ℕ)

noncomputable def Fib (e : B × S) (h : Profile B S → ℝ) (t : Profile B S) : ℝ :=
  ∫ x, ∫ y, h (updateSeller (updateBuyer t e.1 x) e.2 y) ∂m.sellerLaw e.2 ∂m.buyerLaw e.1

noncomputable def hR (e : B × S) (x : Profile B S) : ℝ :=
  (x.1 e.1 - x.2 e.2) * (if e ∈ firstBest m rank x then 1 else 0)

noncomputable def hL (α : ℝ) (e : B × S) (x : Profile B S) : ℝ :=
  (x.1 e.1 - x.2 e.2 + α * (discVirtualValue (m.buyerLaw e.1) (x.1 e.1) -
    discVirtualCost (m.sellerLaw e.2) (x.2 e.2))) * retainProb m rank α e x

variable [∀ i, IsProbabilityMeasure (m.buyerLaw i)] [∀ j, IsProbabilityMeasure (m.sellerLaw j)]

theorem Fib_eq (e : B × S) {s s' : Finset ℝ} (hs : m.buyerLaw e.1 (↑s : Set ℝ)ᶜ = 0)
    (hs' : m.sellerLaw e.2 (↑s' : Set ℝ)ᶜ = 0) (h : Profile B S → ℝ) (t : Profile B S) :
    Fib m e h t = ∑ v ∈ s, (m.buyerLaw e.1).real {v} * ∑ c ∈ s', (m.sellerLaw e.2).real {c} *
      h (updateSeller (updateBuyer t e.1 v) e.2 c) := by
  unfold Fib; rw [integral_eq_sum _ s hs]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [integral_eq_sum _ s' hs']

theorem mem_D_iff (e : B × S) (t : Profile B S) {v c : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1)
    (h1 : p.1 ∈ Ioc ((m.buyerLaw e.1).real (Ioi v)) ((m.buyerLaw e.1).real (Ici v)))
    (h2 : p.2 ∈ Ioc ((m.sellerLaw e.2).real (Iio c)) ((m.sellerLaw e.2).real (Iic c))) :
    p ∈ edgeRankRegion m rank e t ↔
      e ∈ firstBest m rank (updateSeller (updateBuyer t e.1 v) e.2 c) := by
  constructor
  · intro h; have h' := h.2; rwa [bq_eq h1, sq_eq h2] at h'
  · intro h; refine ⟨hp, ?_⟩; rw [bq_eq h1, sq_eq h2]; exact h

theorem D_inter_empty (e : B × S) (t : Profile B S) {v c : ℝ}
    (hfb : e ∉ firstBest m rank (updateSeller (updateBuyer t e.1 v) e.2 c)) :
    edgeRankRegion m rank e t ∩ (Ioc ((m.buyerLaw e.1).real (Ioi v)) ((m.buyerLaw e.1).real (Ici v)) ×ˢ
      Ioc ((m.sellerLaw e.2).real (Iio c)) ((m.sellerLaw e.2).real (Iic c))) = ∅ := by
  ext p; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hpD hpR
  exact hfb ((mem_D_iff m rank e t hpD.1 hpR.1 hpR.2).1 hpD)

theorem volD (e : B × S) (t : Profile B S) (v c : ℝ) :
    (volume (edgeRankRegion m rank e t ∩ (Ioc ((m.buyerLaw e.1).real (Ioi v)) ((m.buyerLaw e.1).real (Ici v)) ×ˢ
      Ioc ((m.sellerLaw e.2).real (Iio c)) ((m.sellerLaw e.2).real (Iic c))))).toReal =
    if e ∈ firstBest m rank (updateSeller (updateBuyer t e.1 v) e.2 c) then
      (m.buyerLaw e.1).real {v} * (m.sellerLaw e.2).real {c} else 0 := by
  split_ifs with hfb
  · have : edgeRankRegion m rank e t ∩ (Ioc ((m.buyerLaw e.1).real (Ioi v)) ((m.buyerLaw e.1).real (Ici v)) ×ˢ
        Ioc ((m.sellerLaw e.2).real (Iio c)) ((m.sellerLaw e.2).real (Iic c))) =
        (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) ∩ (Ioc ((m.buyerLaw e.1).real (Ioi v)) ((m.buyerLaw e.1).real (Ici v)) ×ˢ
        Ioc ((m.sellerLaw e.2).real (Iio c)) ((m.sellerLaw e.2).real (Iic c))) := by
      ext p; constructor
      · rintro ⟨hpD, hpR⟩; exact ⟨hpD.1, hpR⟩
      · rintro ⟨hp, hpR⟩; exact ⟨(mem_D_iff m rank e t hp hpR.1 hpR.2).2 hfb, hpR⟩
    rw [this, vol_rect]
  · rw [D_inter_empty m rank e t hfb]; simp

theorem fib_R (e : B × S) (t : Profile B S) {s s' : Finset ℝ} (hs : m.buyerLaw e.1 (↑s : Set ℝ)ᶜ = 0)
    (hs' : m.sellerLaw e.2 (↑s' : Set ℝ)ᶜ = 0) (hD : IsRankDownSet (edgeRankRegion m rank e t)) :
    Fib m e (hR m rank e) t = ∫ p in edgeRankRegion m rank e t,
      (buyerQuantile (m.buyerLaw e.1) p.1 - sellerQuantile (m.sellerLaw e.2) p.2) := by
  refine Eq.trans ?_ (B2 _ _ s s' hs hs' (fun v c => v - c) hD.measurable hD.subset).symm
  rw [Fib_eq m e hs hs']
  simp only [hR, uv_fst, uv_snd]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [volD m rank e t]
  split_ifs <;> ring

theorem fib_L (α : ℝ) (hα : 0 < α) (e : B × S) (t : Profile B S) {s s' : Finset ℝ}
    (hs : m.buyerLaw e.1 (↑s : Set ℝ)ᶜ = 0) (hs' : m.sellerLaw e.2 (↑s' : Set ℝ)ᶜ = 0)
    (hD : IsRankDownSet (edgeRankRegion m rank e t))
    (hd : IntervalIntegrable (fun z => z ^ (1 / (1 + α) - 1) * (1 - z) ^ (1 / (1 + α) - 1) /
      betaFn (1 / (1 + α)) (1 / (1 + α))) volume 0 1) :
    Fib m e (hL m rank α e) t = betaExpect (1 / (1 + α)) (1 / (1 + α)) (fun z =>
      ∫ p in contractRegion α z (edgeRankRegion m rank e t),
        (buyerQuantile (m.buyerLaw e.1) p.1 - sellerQuantile (m.sellerLaw e.2) p.2 +
          α * (discVirtualValue (m.buyerLaw e.1) (buyerQuantile (m.buyerLaw e.1) p.1) -
            discVirtualCost (m.sellerLaw e.2) (sellerQuantile (m.sellerLaw e.2) p.2)))) := by
  have key : ∀ v c : ℝ, (m.buyerLaw e.1).real {v} * ((m.sellerLaw e.2).real {c} *
      hL m rank α e (updateSeller (updateBuyer t e.1 v) e.2 c)) =
      (v - c + α * (discVirtualValue (m.buyerLaw e.1) v - discVirtualCost (m.sellerLaw e.2) c)) *
      betaExpect (1 / (1 + α)) (1 / (1 + α)) (fun z => (volume (contractRegion α z
        (edgeRankRegion m rank e t) ∩ (Ioc ((m.buyerLaw e.1).real (Ioi v)) ((m.buyerLaw e.1).real (Ici v)) ×ˢ
        Ioc ((m.sellerLaw e.2).real (Iio c)) ((m.sellerLaw e.2).real (Iic c))))).toReal) := by
    intro v c
    simp only [hL, uv_fst, uv_snd]
    unfold retainProb
    simp only [uv_fst, uv_snd, erR_update]
    split_ifs with hfb
    · by_cases h0 : (m.buyerLaw e.1).real {v} * (m.sellerLaw e.2).real {c} = 0
      · have hz : betaExpect (1 / (1 + α)) (1 / (1 + α)) (fun z => (volume (contractRegion α z
            (edgeRankRegion m rank e t) ∩ (Ioc ((m.buyerLaw e.1).real (Ioi v)) ((m.buyerLaw e.1).real (Ici v)) ×ˢ
            Ioc ((m.sellerLaw e.2).real (Iio c)) ((m.sellerLaw e.2).real (Iic c))))).toReal) = 0 := by
          refine bE_zero fun z _ => ?_
          have h0' : volume (Ioc ((m.buyerLaw e.1).real (Ioi v)) ((m.buyerLaw e.1).real (Ici v)) ×ˢ
              Ioc ((m.sellerLaw e.2).real (Iio c)) ((m.sellerLaw e.2).real (Iic c))) = 0 := by
            rw [vol_rect_full]; rcases mul_eq_zero.1 h0 with h | h <;> simp [h]
          simp [measure_mono_null inter_subset_right h0']
        rw [hz, mul_zero, ← mul_assoc, h0, zero_mul]
      · unfold betaExpect
        rw [← mul_assoc]
        have : ∀ (H : ℝ → ℝ) (k : ℝ), ∫ z in (0:ℝ)..1, H z / k * (z ^ (1 / (1 + α) - 1) *
            (1 - z) ^ (1 / (1 + α) - 1) / betaFn (1 / (1 + α)) (1 / (1 + α))) =
            k⁻¹ * ∫ z in (0:ℝ)..1, H z * (z ^ (1 / (1 + α) - 1) *
            (1 - z) ^ (1 / (1 + α) - 1) / betaFn (1 / (1 + α)) (1 / (1 + α))) := by
          intro H k; rw [← intervalIntegral.integral_const_mul]; congr 1; ext z; ring
        rw [this]
        have aux : ∀ k l I : ℝ, k ≠ 0 → k * (l * (k⁻¹ * I)) = l * I := by
          intro k l I hk; field_simp
        exact aux _ _ _ h0
    · have hz : betaExpect (1 / (1 + α)) (1 / (1 + α)) (fun z => (volume (contractRegion α z
          (edgeRankRegion m rank e t) ∩ (Ioc ((m.buyerLaw e.1).real (Ioi v)) ((m.buyerLaw e.1).real (Ici v)) ×ˢ
          Ioc ((m.sellerLaw e.2).real (Iio c)) ((m.sellerLaw e.2).real (Iic c))))).toReal) = 0 := by
        refine bE_zero fun z hz => ?_
        have : contractRegion α z (edgeRankRegion m rank e t) ∩
            (Ioc ((m.buyerLaw e.1).real (Ioi v)) ((m.buyerLaw e.1).real (Ici v)) ×ˢ
            Ioc ((m.sellerLaw e.2).real (Iio c)) ((m.sellerLaw e.2).real (Iic c))) = ∅ := by
          rw [← subset_empty_iff, ← D_inter_empty m rank e t hfb]
          exact inter_subset_inter_left _ (contract_sub hα hz hD)
        rw [this]; simp
      rw [hz]; simp
  rw [Fib_eq m e hs hs']
  simp_rw [Finset.mul_sum, key]
  rw [bE_sum s s' _ _ (fun v c => ii_H α hD.measurable (measurableSet_Ioc.prod measurableSet_Ioc)
    (by rw [vol_rect_full]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hd)]
  apply bE_congr; intro z hz
  exact (B2 _ _ s s' hs hs' (fun v c => v - c + α * (discVirtualValue (m.buyerLaw e.1) v -
    discVirtualCost (m.sellerLaw e.2) c)) (contract_meas hz hD.measurable)
    ((contract_sub hα hz hD).trans hD.subset)).symm

end Market

section Global

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

theorem split_seller (m : Market B S) (hm : m.IsValid) (j : S)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m)) (h : Profile B S → ℝ) :
    ∫ t, h t ∂typeMeasure m = ∫ t, (∫ y, h (updateSeller t j y) ∂m.sellerLaw j) ∂typeMeasure m := by
  have : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hm.buyerLaw_valid i).1
  have : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hm.sellerLaw_valid j).1
  have hh := hint h
  have hg := hint (fun t => ∫ y, h (updateSeller t j y) ∂m.sellerLaw j)
  unfold typeMeasure buyerMeasure sellerMeasure at *
  rw [integral_prod h hh, integral_prod _ hg]
  refine integral_congr_ae ?_
  filter_upwards [hh.prod_right_ae] with v hv
  exact WBB.AuxW.integral_update m.sellerLaw j (fun c => h (v, c)) hv

theorem split_buyer (m : Market B S) (hm : m.IsValid) (i : B)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m)) (h : Profile B S → ℝ) :
    ∫ t, h t ∂typeMeasure m = ∫ t, (∫ x, h (updateBuyer t i x) ∂m.buyerLaw i) ∂typeMeasure m := by
  have : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hm.buyerLaw_valid i).1
  have : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hm.sellerLaw_valid j).1
  have hh := hint h
  have hg := hint (fun t => ∫ x, h (updateBuyer t i x) ∂m.buyerLaw i)
  unfold typeMeasure buyerMeasure sellerMeasure at *
  rw [integral_prod_symm h hh, integral_prod_symm _ hg]
  refine integral_congr_ae ?_
  filter_upwards [hh.prod_left_ae] with c hc
  exact WBB.AuxW.integral_update m.buyerLaw i (fun v => h (v, c)) hc

theorem int_fib (m : Market B S) (hm : m.IsValid)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m)) (e : B × S) (h : Profile B S → ℝ) :
    ∫ t, h t ∂typeMeasure m = ∫ t, Fib m e h t ∂typeMeasure m :=
  (split_seller m hm e.2 hint h).trans
    (split_buyer m hm e.1 hint (fun t => ∫ y, h (updateSeller t e.2 y) ∂m.sellerLaw e.2))

theorem sup_eq_fb (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (t : Profile B S) :
    (⨆ M : m.family, gft (M : Finset (B × S)) t) = gft (firstBest m rank t) t := by
  have hmem : firstBest m rank t ∈ m.family :=
    (Comb.tbm_spec m rank hm hrank (fun M => (gft M t : EReal))).1
  apply le_antisymm
  · have : Nonempty m.family := ⟨⟨firstBest m rank t, hmem⟩⟩
    exact ciSup_le fun M => Comb.gft_le_firstBest m rank hm hrank t M.2
  · refine le_ciSup (f := fun M : m.family => gft (M : Finset (B × S)) t)
      ⟨gft (firstBest m rank t) t, ?_⟩ ⟨firstBest m rank t, hmem⟩
    rintro _ ⟨M, rfl⟩; exact Comb.gft_le_firstBest m rank hm hrank t M.2

theorem sup_eq (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (t : Profile B S) :
    (⨆ M : m.family, gft (M : Finset (B × S)) t) = ∑ e ∈ m.edges, hR m rank e t := by
  have hmem : firstBest m rank t ∈ m.family :=
    (Comb.tbm_spec m rank hm hrank (fun M => (gft M t : EReal))).1
  rw [sup_eq_fb m hm rank hrank t]
  unfold gft hR
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1; ext e; simp only [Finset.mem_filter]; constructor
  · intro he; exact ⟨Comb.family_subset_edges m hm hmem he, he⟩
  · intro h; exact h.2

theorem obj_eq (m : Market B S) (hm : IsUnitMarket m) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (α : ℝ) (hα : 0 < α)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m)) :
    ordGFT m (qAlpha m rank α) + α * virtGFT m (qAlpha m rank α) =
      ∫ t, ∑ e ∈ m.edges, hL m rank α e t ∂typeMeasure m := by
  unfold ordGFT virtGFT
  rw [← integral_const_mul, ← integral_add (hint _) (hint _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  have hq := (qAlpha_marginal m hm rank hrank α hα.le t).2.2.2.2
  simp only [hq, hL]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem pointwise (m : Market B S) (rank : Finset (B × S) → ℕ)
    [∀ i, IsProbabilityMeasure (m.buyerLaw i)] [∀ j, IsProbabilityMeasure (m.sellerLaw j)]
    (hm : IsUnitMarket m) (hfs : IsFiniteSupportMarket m) (hrank : IsTieOrder m rank)
    (α : ℝ) (hα : 0 < α)
    (hd : IntervalIntegrable (fun z => z ^ (1 / (1 + α) - 1) * (1 - z) ^ (1 / (1 + α) - 1) /
      betaFn (1 / (1 + α)) (1 / (1 + α))) volume 0 1) (e : B × S) (t : Profile B S) :
    gCoeff α * Fib m e (hR m rank e) t ≤ Fib m e (hL m rank α e) t := by
  obtain ⟨s, hs⟩ := hfs.1 e.1
  obtain ⟨s', hs'⟩ := hfs.2 e.2
  have hD := edgeRankRegion_downSet m hm rank hrank e t
  rw [fib_R m rank e t hs hs' hD, fib_L m rank α hα e t hs hs' hD hd]
  exact (lemma_4_3 _ _ (hm.2.1 e.1) (hm.2.2 e.2) (hfs.1 e.1) (hfs.2 e.2) _ hD α hα).1

theorem main (m : Market B S) (hm : IsUnitMarket m) (hfs : IsFiniteSupportMarket m)
    (rank : Finset (B × S) → ℕ) (hrank : IsCardTieOrder m rank) (α : ℝ) (hα : 0 < α) :
    gCoeff α * firstBestGFT m ≤
        ordGFT m (qAlpha m rank α) + α * virtGFT m (qAlpha m rank α) ∧
      1 / 2 * firstBestGFT m ≤ gCoeff α * firstBestGFT m ∧
      (0 < firstBestGFT m → 1 / 2 * firstBestGFT m < gCoeff α * firstBestGFT m) := by
  have : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hm.1.buyerLaw_valid i).1
  have : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hm.1.sellerLaw_valid j).1
  have hint := (finiteSupport_ae_integrable m hm hfs).2
  have hU : IsSupportedOnUnit (Measure.dirac (0:ℝ)) := by
    unfold IsSupportedOnUnit; rw [Measure.dirac_apply' _ measurableSet_Icc]; simp
  have hF : IsFiniteSupportLaw (Measure.dirac (0:ℝ)) :=
    ⟨{0}, by rw [Measure.dirac_apply' _ (MeasurableSet.compl (by simp))]; simp⟩
  have hE : IsRankDownSet (∅ : Set (ℝ × ℝ)) :=
    ⟨MeasurableSet.empty, empty_subset _, fun _ _ _ _ h => absurd h (notMem_empty _)⟩
  have hg : 1 / 2 < gCoeff α := (lemma_4_3 _ _ hU hU hF hF ∅ hE α hα).2
  have hbeta : betaFn (1 / (1 + α)) (1 / (1 + α)) ≠ 0 := by
    intro h; rw [gCoeff, h, div_zero] at hg; norm_num at hg
  have hd : IntervalIntegrable (fun z => z ^ (1 / (1 + α) - 1) * (1 - z) ^ (1 / (1 + α) - 1) /
      betaFn (1 / (1 + α)) (1 / (1 + α))) volume 0 1 := by
    have : IntervalIntegrable (fun z => z ^ (1 / (1 + α) - 1) * (1 - z) ^ (1 / (1 + α) - 1))
        volume 0 1 := by
      by_contra hc; exact hbeta (intervalIntegral.integral_undef hc)
    exact this.div_const _
  have hFB : firstBestGFT m = ∑ e ∈ m.edges, ∫ t, hR m rank e t ∂typeMeasure m := by
    unfold firstBestGFT; simp_rw [sup_eq m hm.1 rank hrank.1]
    exact integral_finsetSum _ (fun e _ => hint _)
  have hFB0 : 0 ≤ firstBestGFT m := by
    unfold firstBestGFT; refine integral_nonneg fun t => ?_
    rw [sup_eq_fb m hm.1 rank hrank.1 t]
    have := Comb.gft_le_firstBest m rank hm.1 hrank.1 t (Comb.AuxC.empty_mem m hm.1)
    simpa [gft] using this
  refine ⟨?_, mul_le_mul_of_nonneg_right hg.le hFB0, fun hpos => mul_lt_mul_of_pos_right hg hpos⟩
  rw [obj_eq m hm rank hrank.1 α hα hint, integral_finsetSum _ (fun e _ => hint _), hFB,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [int_fib m hm.1 hint e (hR m rank e), int_fib m hm.1 hint e (hL m rank α e),
    ← integral_const_mul]
  exact integral_mono (hint _) (hint _) fun t => pointwise m rank hm hfs hrank.1 α hα hd e t

end Global

end SecondBestMatch.L49Aux

open SecondBestMatch in
theorem solution {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (m : Market B S) (hm : IsUnitMarket m) (hfs : IsFiniteSupportMarket m)
    (rank : Finset (B × S) → ℕ) (hrank : IsCardTieOrder m rank) (α : ℝ) (hα : 0 < α) :
    gCoeff α * firstBestGFT m ≤
        ordGFT m (qAlpha m rank α) + α * virtGFT m (qAlpha m rank α) ∧
      1 / 2 * firstBestGFT m ≤ gCoeff α * firstBestGFT m ∧
      (0 < firstBestGFT m → 1 / 2 * firstBestGFT m < gCoeff α * firstBestGFT m) :=
  SecondBestMatch.L49Aux.main m hm hfs rank hrank α hα
