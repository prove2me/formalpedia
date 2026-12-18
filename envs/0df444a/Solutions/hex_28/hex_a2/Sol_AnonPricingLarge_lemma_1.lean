-- Prove2me | solution 1 for AnonPricingLarge.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:58:37.250383+00:00
-- url     : https://prove2.me/submissions/1b42217e-3491-497d-a80e-31347a7b7dc1

import Theorems.hex_aa.hex_82.Thm_AnonPricingLarge_triangle_pay
import Theorems.hex_e1.hex_1a.Thm_AnonPricingLarge_sequential_feasible
import Definitions.hex_d6.hex_ba.Def_AnonPricingLarge_OPT
import Definitions.hex_7d.hex_47.Def_AnonPricingLarge_SPP
import Definitions.hex_36.hex_c9.Def_QuerySampleRev_rStar

open MeasureTheory Set AnonPricingLarge QuerySampleRev Filter
open Topology
open scoped ENNReal
noncomputable section

private abbrev eligible {n : ℕ} (p v : Fin n → ℝ) (k : ℕ) (i : Fin n) : Prop :=
  p i ≤ v i ∧ (Finset.univ.filter fun j => (p i < p j ∨ p j = p i ∧ j < i) ∧ p j ≤ v j).card < k

private lemma supply_cap {n : ℕ} (p v : Fin n → ℝ) (k : ℕ) :
    (Finset.univ.filter (fun i => p i ≤ v i ∧
    (Finset.univ.filter fun j => (p i < p j ∨ p j = p i ∧ j < i) ∧ p j ≤ v j).card < k)).card ≤ k := by
  classical
  let W := Finset.univ.filter (eligible p v k)
  suffices W.card ≤ k by convert! this using 5
  rcases W.eq_empty_or_nonempty with h | h
  · simp [h]
  let key (i : Fin n) := toLex (-p i,i)
  obtain ⟨i,hi,hmax⟩ := W.exists_max_image key h
  have hi' : eligible p v k i := (Finset.mem_filter.mp hi).2
  have hsub : W.erase i ⊆ Finset.univ.filter (fun j => (p i < p j ∨ p j = p i ∧ j < i) ∧ p j ≤ v j) := by
    intro j hj
    have hj' := Finset.mem_of_mem_erase hj
    have hj'' : eligible p v k j := (Finset.mem_filter.mp hj').2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, hj''.1⟩
    have hkey : key j < key i := lt_of_le_of_ne (hmax j hj') (fun he =>
      Finset.ne_of_mem_erase hj (congrArg (fun a => (ofLex a).2) he))
    simpa [key,Prod.Lex.toLex_lt_toLex] using hkey
  have hc := Finset.card_le_card hsub
  have hlt := hi'.2
  have hh := Finset.card_erase_add_one hi
  omega

private lemma eligible_meas {n : ℕ} (p : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    MeasurableSet {v | eligible p v k i} := by
  classical
  let prior (j : Fin n) := p i < p j ∨ p j = p i ∧ j < i
  have hj (j : Fin n) : MeasurableSet {v : Fin n → ℝ | prior j ∧ p j ≤ v j} := by
    by_cases h : prior j
    · simpa [h] using (measurableSet_le measurable_const (measurable_pi_apply j) : MeasurableSet {v : Fin n → ℝ | p j ≤ v j})
    · simp [h]
  have hm : Measurable (fun v : Fin n → ℝ => ∑ j : Fin n, if prior j ∧ p j ≤ v j then 1 else (0:ℕ)) := by
    apply Finset.measurable_fun_sum
    intro j _; exact Measurable.ite (hj j) measurable_const measurable_const
  have hcard : Measurable (fun v : Fin n → ℝ => (Finset.univ.filter (fun j => prior j ∧ p j ≤ v j)).card) := by
    convert! hm using 1
    funext v
    rw [← Finset.sum_filter]; simp
  exact (measurableSet_le measurable_const (measurable_pi_apply i)).inter (measurableSet_lt hcard measurable_const)


private lemma greedy {n : ℕ} (k : ℕ) (p v x : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hs : ∑ i, x i ≤ k)
    (hacc : ∀ i, v i < p i → x i = 0) :
    ∑ i, p i*x i ≤ ∑ i, if eligible p v k i then p i else 0 := by
  classical
  let A := Finset.univ.filter fun i => p i ≤ v i
  let W := Finset.univ.filter (eligible p v k)
  have hW (i : Fin n) : i ∈ W ↔ eligible p v k i := by simp [W]
  have hA (i : Fin n) : i ∈ A ↔ p i ≤ v i := by simp [A]
  have hsub : W ⊆ A := fun i hi => (hA i).2 ((hW i).1 hi).1
  rw [← Finset.sum_filter]
  change _ ≤ ∑ i ∈ W, p i
  by_cases hall : A ⊆ W
  · rw [← W.sum_add_sum_compl (fun i => p i*x i)]
    have he : ∑ i ∈ Wᶜ, p i*x i = 0 := Finset.sum_eq_zero fun i hi => by
      rw [hacc i (lt_of_not_ge (fun h => Finset.mem_compl.mp hi (hall ((hA i).2 h)))),mul_zero]
    rw [he,add_zero]; apply Finset.sum_le_sum; intro i _; exact mul_le_of_le_one_right (hp i) (hx i).2
  let key (i : Fin n) := toLex (-p i,i)
  obtain ⟨t,ht,hmin⟩ := (A \ W).exists_min_image key (Finset.sdiff_nonempty.mpr hall)
  have hT := Finset.mem_sdiff.mp ht
  let E := Finset.univ.filter fun j => (p t < p j ∨ p j = p t ∧ j < t) ∧ p j ≤ v j
  have hecard : k ≤ E.card := by
    by_contra! h
    exact hT.2 ((hW t).2 ⟨(hA t).1 hT.1,h⟩)
  have heW : E ⊆ W := by
    intro j hj
    obtain ⟨hj',hacc'⟩ := (Finset.mem_filter.mp hj).2
    by_contra hn
    have hkey := hmin j (Finset.mem_sdiff.mpr ⟨(hA j).2 hacc',hn⟩)
    apply (not_lt_of_ge hkey)
    simpa [key,Prod.Lex.toLex_lt_toLex] using hj'
  have hc : W.card = k := le_antisymm (supply_cap p v k) (hecard.trans (Finset.card_le_card heW))
  have heq : E = W := Finset.eq_of_subset_of_card_le heW (by omega)
  have hhigh (i : Fin n) (hi : i ∈ W) : p t ≤ p i := by
    rw [← heq] at hi
    rcases (Finset.mem_filter.mp hi).2.1 with h | h
    · exact h.le
    · exact h.1.ge
  have hlow (i : Fin n) (hi : i ∈ Wᶜ) : (p i-p t)*x i ≤ 0 := by
    by_cases h : p i ≤ v i
    · have hkey := hmin i (Finset.mem_sdiff.mpr ⟨(hA i).2 h,Finset.mem_compl.mp hi⟩)
      have hh : p i ≤ p t := by
        by_contra! hn
        exact hkey.not_gt ((Prod.Lex.toLex_lt_toLex).mpr (Or.inl (neg_lt_neg hn)))
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (hx i).1
    · simp [hacc i (lt_of_not_ge h)]
  calc
    _ = p t * (∑ i, x i) + ∑ i, (p i-p t)*x i := by rw [Finset.mul_sum,←Finset.sum_add_distrib]; congr 1; ext i; ring
    _ ≤ p t*k + ∑ i ∈ W, (p i-p t) := by
      apply add_le_add (mul_le_mul_of_nonneg_left hs (hp t))
      rw [← W.sum_add_sum_compl (fun i => (p i-p t)*x i)]
      apply (add_le_add (Finset.sum_le_sum (fun i hi => mul_le_of_le_one_right (sub_nonneg.mpr (hhigh _ hi)) (hx i).2))
        (Finset.sum_nonpos hlow)).trans
      simp
    _ = _ := by simp [Finset.sum_sub_distrib,hc]; ring

private def region {n : ℕ} (H : Finset (Fin n)) (T : ℝ) (i j : Fin n) : Set ℝ :=
  if j = i then Ici T else if j ∈ H then Iio T else univ

private def solo {n : ℕ} (H : Finset (Fin n)) (T : ℝ) (i : Fin n) :=
  pi univ (region H T i)

private lemma solo_iff {n : ℕ} (H : Finset (Fin n)) (T : ℝ) (i : Fin n) (v : Fin n → ℝ) :
    v ∈ solo H T i ↔ T ≤ v i ∧ ∀ j ∈ H, j ≠ i → v j < T := by
  simp only [solo,mem_univ_pi]
  constructor
  · intro h; exact ⟨by simpa [region] using h i,fun j hj hn => by simpa [region,hj,hn] using h j⟩
  · rintro ⟨hi,h⟩ j
    by_cases hj : j = i
    · subst j; simpa [region] using hi
    · by_cases hm : j ∈ H
      · simpa [region,hj,hm] using h j hm hj
      · simp [region,hj,hm]

private lemma solo_meas {n : ℕ} (H : Finset (Fin n)) (T : ℝ) (i : Fin n) :
    MeasurableSet (solo H T i) := by
  apply MeasurableSet.pi (Set.to_countable _)
  intro j _
  unfold region; split_ifs <;> measurability

private lemma solo_revenue {n : ℕ} (H : Finset (Fin n)) (F : Fin n → ProbabilityMeasure ℝ) (r : Fin n → ℝ)
    (hr : ∀ i ∈ H, 0 < r i)
    (htail : ∀ i ∈ H, ∀ T : ℕ, (F i : Measure ℝ).real (Ici (T:ℝ)) = r i/(r i+T))
    (i : Fin n) (hi : i ∈ H) :
    Tendsto (fun T : ℕ => (profileLaw F).real (solo H T i)*(T:ℝ)) atTop (𝓝 (r i)) := by
  classical
  have hre (T : ℕ) : (profileLaw F).real (solo H T i)*(T:ℝ) =
      (r i - r i^2/(r i+T)) * ∏ j ∈ Finset.univ.erase i,
        (if j ∈ H then 1-r j/(r j+T) else 1) := by
    simp only [profileLaw,measureReal_def,solo,Measure.pi_pi,ENNReal.toReal_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
        ((F j : Measure ℝ) (region H T i j)).toReal = if j ∈ H then 1-r j/(r j+T) else 1 := by
      by_cases hH : j ∈ H
      · simp only [region,if_neg (Finset.ne_of_mem_erase hj),if_pos hH]
        change (F j : Measure ℝ).real (Iio (T:ℝ)) = _
        rw [← compl_Ici,measureReal_compl measurableSet_Ici,probReal_univ,htail j hH]
      · simp [region,Finset.ne_of_mem_erase hj,hH]
    rw [Finset.prod_congr rfl h]
    simp only [region,if_pos rfl]
    change (F i : Measure ℝ).real (Ici (T:ℝ)) * _ * _ = _
    rw [htail i hi]
    have hn : r i+T ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (hr i hi) (Nat.cast_nonneg _))
    field_simp; ring
  simp_rw [hre]
  have ht (z c : ℝ) : Tendsto (fun T : ℕ => z/(c+T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ c tendsto_natCast_atTop_atTop)
  have hprod := tendsto_finsetProd (Finset.univ.erase i) (f:=fun j (T:ℕ) => if j ∈ H then 1-r j/(r j+T) else 1)
    (a:=fun _ => (1:ℝ)) (fun j _ => by
      by_cases hH : j ∈ H
      · simpa [hH] using (ht (r j) (r j)).const_sub 1
      · simpa [hH] using (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds))
  simpa using (((ht (r i^2) (r i)).const_sub (r i)).mul hprod)

private def quiet {n : ℕ} (H : Finset (Fin n)) (T : ℝ) : Set (Fin n → ℝ) :=
  {v | ∀ i ∈ H, v i < T}

private lemma quiet_meas {n : ℕ} (H : Finset (Fin n)) (T : ℝ) : MeasurableSet (quiet H T) := by
  unfold quiet
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) measurable_const

private lemma sequential_limit {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (F : Fin n → ProbabilityMeasure ℝ) (H : Finset (Fin n))
    (r p : Fin n → ℝ) (hr : ∀ i ∈ H, 0 < r i) (hp : ∀ i, 0 ≤ p i)
    (htail : ∀ i ∈ H, ∀ T : ℕ, (F i : Measure ℝ).real (Ici (T:ℝ)) = r i/(r i+T))
    (X : (Fin n → ℝ) → Fin n → ℝ) (hXm : Measurable X)
    (hX : ∀ v i, 0 ≤ X v i ∧ X v i ≤ 1) (hcap : ∀ v, ∑ i, X v i ≤ k) :
    ENNReal.ofReal (∑ i, if i ∈ H then r i else
      ∫ v, if p i ≤ v i then p i * X v i else 0 ∂profileLaw F) ≤ SPP k F := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  let price (T : ℕ) (i : Fin n) : ℝ := if i ∈ H then (T:ℝ) else p i
  let B (i : Fin n) := {v : Fin n → ℝ | p i ≤ v i}
  let alloc (T : ℕ) (v : Fin n → ℝ) (i : Fin n) : ℝ := if i ∈ H then (if v ∈ solo H T i then 1 else 0)
    else (if v ∈ quiet H T ∩ B i then X v i else 0)
  have hmB i : MeasurableSet (B i) := measurableSet_le measurable_const (measurable_pi_apply _)
  have hma T i : Measurable (fun v => alloc T v i) := by
    by_cases hi : i ∈ H
    · simp only [alloc,if_pos hi]; exact Measurable.ite (solo_meas H T i) measurable_const measurable_const
    · simp only [alloc,if_neg hi]; exact Measurable.ite ((quiet_meas _ _).inter (hmB i)) ((measurable_pi_apply i).comp hXm) measurable_const
  have hab T v i : 0 ≤ alloc T v i ∧ alloc T v i ≤ 1 := by
    dsimp [alloc]; split_ifs <;> first | exact hX v i | norm_num
  have hap T v : ∑ i, alloc T v i ≤ k := by
    by_cases hv : v ∈ quiet H T
    · apply (Finset.sum_le_sum (g:=X v) (fun i _ => ?_)).trans (hcap v)
      by_cases hi : i ∈ H
      · have hns : v ∉ solo H T i := fun h => (hv i hi).not_ge ((solo_iff _ _ _ _).1 h).1
        simpa [alloc,hi,hns] using (hX v i).1
      · dsimp [alloc]; rw [if_neg hi]; split_ifs <;> simp [hX]
    · by_cases hx : ∃ i ∈ H, v ∈ solo H T i
      · obtain ⟨i,hi,ht⟩ := hx
        have hun (j : Fin n) (hj : j ≠ i) : alloc T v j = 0 := by
          by_cases hjH : j ∈ H
          · have hns : v ∉ solo H T j := fun h => (((solo_iff _ _ _ _).1 ht).2 j hjH hj).not_ge ((solo_iff _ _ _ _).1 h).1
            simp [alloc,hjH,hns]
          · simp [alloc,hjH,hv]
        rw [Finset.sum_eq_single i (fun j _ hj => hun j hj) (by simp)]
        exact (hab T v i).2.trans (by exact_mod_cast hk)
      · have hz (i : Fin n) : alloc T v i = 0 := by
          by_cases hi : i ∈ H
          · have hn : v ∉ solo H T i := fun h => hx ⟨i,hi,h⟩
            simp [alloc,hi,hn]
          · simp [alloc,hi,hv]
        simp [hz]
  have hac T v i (h : v i < price T i) : alloc T v i = 0 := by
    by_cases hi : i ∈ H
    · have hn : v ∉ solo H T i := fun hh => (by simpa [price,hi] using h : v i < (T:ℝ)).not_ge ((solo_iff _ _ _ _).1 hh).1
      simp [alloc,hi,hn]
    · have hn : v ∉ B i := (by simpa [price,hi] using h : v i < p i).not_ge
      simp [alloc,hi,hn]
  have hpT T i : 0 ≤ price T i := by unfold price; split <;> simp [hp]
  have hint T i : Integrable (fun v => price T i * alloc T v i) (profileLaw F) :=
    Integrable.of_bound ((hma T i).const_mul _).aestronglyMeasurable (price T i) (.of_forall fun v => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hpT _ _) (hab _ _ _).1)]
      exact mul_le_of_le_one_right (hpT _ _) (hab _ _ _).2)
  have hT (T : ℕ) : ENNReal.ofReal (∑ i, ∫ v, price T i*alloc T v i ∂profileLaw F) ≤ SPP k F := by
    rw [← integral_finsetSum _ (fun i _ => hint T i),ofReal_integral_eq_lintegral_ofReal
      (integrable_finsetSum _ (fun i _ => hint T i)) (.of_forall fun v => Finset.sum_nonneg (fun i _ => mul_nonneg (hpT _ _) (hab _ _ _).1))]
    apply le_trans _ (le_iSup_of_le (price T) (le_iSup_of_le (hpT T) le_rfl) : sppRevenue k F (price T) ≤ SPP k F)
    apply lintegral_mono; intro v
    have hh := ENNReal.ofReal_le_ofReal (greedy k (price T) v (alloc T v) (hpT T) (hab T v) (hap T v) (hac T v))
    apply hh.trans
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by split_ifs <;> simp [hpT])]
    apply Finset.sum_le_sum; intro i _
    split_ifs <;> simp_all [eligible]
  have hlim (i : Fin n) : Tendsto (fun T : ℕ => ∫ v, price T i*alloc T v i ∂profileLaw F) atTop
      (𝓝 (if i ∈ H then r i else ∫ v, if p i ≤ v i then p i * X v i else 0 ∂profileLaw F)) := by
    by_cases hi : i ∈ H
    · simp only [if_pos hi]
      have he (T : ℕ) : (∫ v, price T i*alloc T v i ∂profileLaw F) = (profileLaw F).real (solo H T i)*(T:ℝ) := by
        have hf : (fun v => price T i*alloc T v i) = (solo H T i).indicator (fun _ => (T:ℝ)) := by
          funext v; by_cases h : v ∈ solo H T i <;> simp [alloc,price,hi,h,Set.indicator]
        rw [hf,integral_indicator_const _ (solo_meas _ _ _),smul_eq_mul]
      simpa only [he] using solo_revenue H F r hr htail i hi
    · simp only [if_neg hi]
      apply tendsto_integral_of_dominated_convergence (fun _ => p i)
        (fun T => (hint T i).aestronglyMeasurable) (integrable_const _)
      · intro T; apply Filter.Eventually.of_forall; intro v
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hpT _ _) (hab _ _ _).1)]
        exact (mul_le_of_le_one_right (hpT _ _) (hab _ _ _).2).trans_eq (if_neg hi)
      · apply Filter.Eventually.of_forall; intro v
        have hv : ∀ᶠ T : ℕ in atTop, v ∈ quiet H T := by
          apply Filter.Eventually.mono ((Filter.eventually_all).2 (fun j : Fin n => (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (v j)))
          intro T h j _; exact h j
        apply Filter.Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [hv] with T h
        by_cases hB : p i ≤ v i <;> simp [alloc,B,price,hi,h,hB]
  exact le_of_tendsto (ENNReal.tendsto_ofReal (tendsto_finsetSum _ (fun i _ => hlim i))) (.of_forall hT)

private lemma resample {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (i : Fin n) :
    MeasurePreserving (fun z : ℝ × (Fin n → ℝ) => Function.update z.2 i z.1)
      ((F i : Measure ℝ).prod (profileLaw F)) (profileLaw F) := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  have hm : Measurable (fun z : ℝ × (Fin n → ℝ) => Function.update z.2 i z.1) :=
    measurable_update'.comp measurable_swap
  refine ⟨hm,(Measure.pi_eq (fun S hS => ?_)).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.pi (Set.to_countable _) (fun j _ => hS j))]
  have he : (fun z : ℝ × (Fin n → ℝ) => Function.update z.2 i z.1) ⁻¹' pi univ S =
      (S i) ×ˢ (pi univ (Function.update S i univ)) := by
    ext z
    simp only [mem_preimage,mem_univ_pi,mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i,?_⟩
      intro j
      by_cases hj : j = i
      · subst j; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨ht,h⟩ j
      by_cases hj : j = i
      · subst j; simpa using ht
      · simpa [Function.update_of_ne hj] using h j
  rw [he,Measure.prod_prod,profileLaw,Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self,measure_univ,one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma resample_integral {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (i : Fin n) (g : (Fin n → ℝ) → ℝ)
    (hg : Integrable g (profileLaw F)) :
    Integrable (fun t => ∫ v, g (Function.update v i t) ∂profileLaw F) (F i : Measure ℝ) ∧
    (∫ t, ∫ v, g (Function.update v i t) ∂profileLaw F ∂(F i : Measure ℝ)) =
      ∫ v, g v ∂profileLaw F := by
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  have hm := resample F i
  have hi := hm.integrable_comp_of_integrable hg
  refine ⟨hi.integral_prod_left,?_⟩
  refine (integral_prod _ hi).symm.trans ?_
  conv_rhs => rw [← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable (hm.map_eq.symm ▸ hg.aestronglyMeasurable)).symm

private lemma density_integral {a p v : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hv : p ≤ v) :
    ∫⁻ z in Ico p v, ENNReal.ofReal (a/(a+z)^2) = ENNReal.ofReal (a/(a+p)-a/(a+v)) := by
  have hc : ContinuousOn (fun z : ℝ => a/(a+z)^2) (uIcc p v) := by
    apply continuousOn_const.div ((continuous_const.add continuous_id).pow 2).continuousOn
    intro z hz
    rw [uIcc_of_le hv] at hz
    exact pow_ne_zero _ (by change a+z ≠ 0; linarith [hz.1])
  have hi := hc.intervalIntegrable (μ:=volume)
  rw [Measure.restrict_congr_set (μ:=volume) (Ico_ae_eq_Ioc (a:=p) (b:=v)),
    ← ofReal_integral_eq_lintegral_ofReal hi.1 (Eventually.of_forall (fun _ => by positivity)),
    ← intervalIntegral.integral_of_le hv]
  congr 1
  have hd (z : ℝ) (hz : z ∈ uIcc p v) :
      HasDerivAt (fun y => -a/(a+y)) (a/(a+z)^2) z := by
    rw [uIcc_of_le hv] at hz
    convert (hasDerivAt_const z (-a)).div ((hasDerivAt_id z).const_add a) (by dsimp; linarith [hz.1]) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; ring

private lemma equal_tail (r : ℝ) (hr : 0 < r) (hp : IsProbabilityMeasure (triLaw r 0))
    (T : ℝ) (hT : 0 ≤ T) :
    (triLaw r 0).real (Ici T) = r/(r+T) := by
  have hd : triLaw r 0 (Iio T) = ENNReal.ofReal (1-r/(r+T)) := by
    rw [triLaw,if_pos rfl,withDensity_apply _ measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
    have he : Iio T ∩ Ici 0 = Ico 0 T := by ext z; simp [and_comm]
    rw [he,density_integral hr le_rfl hT]; simp [hr.ne']
  have h : 0 ≤ 1-r/(r+T) := by
    apply sub_nonneg.mpr; apply (div_le_one (by positivity)).2; linarith
  have hm : (triLaw r 0).real (Iio T) = 1-r/(r+T) := by rw [measureReal_def,hd,ENNReal.toReal_ofReal h]
  rw [← compl_Iio,measureReal_compl measurableSet_Iio,probReal_univ,hm]; ring

theorem solution (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (r q : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (hF : ∀ i, (F i : Measure ℝ) = triLaw (r i) (q i)) :
    OPT k F = SPP k F := by
  classical
  apply le_antisymm _ (sequential_feasible k F)
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  apply iSup_le; intro M; apply iSup_le; intro hf
  obtain ⟨hmA,hmP,ha,hfeas,hip,hip',hic,hir⟩ := hf
  let H := Finset.univ.filter (fun i => q i = 0)
  let p := fun i => r i/q i
  have hp i : 0 ≤ p i := div_nonneg (hr i).le (hq0 i)
  have hrt (i : Fin n) (hi : i ∈ H) (T : ℕ) :
      (F i : Measure ℝ).real (Ici (T:ℝ)) = r i/(r i+T) := by
    have he : (F i : Measure ℝ) = triLaw (r i) 0 := (hF i).trans (by rw [(Finset.mem_filter.mp hi).2])
    have hiP : IsProbabilityMeasure (triLaw (r i) 0) := he ▸ (inferInstance : IsProbabilityMeasure (F i : Measure ℝ))
    rw [he]; exact equal_tail _ (hr i) hiP _ (by positivity)
  have hrev := sequential_limit k hk F H r p (fun i _ => hr i) hp hrt M.alloc hmA ha hfeas
  apply le_trans _ hrev
  apply ENNReal.ofReal_le_ofReal
  rw [integral_finsetSum _ (fun i _ => hip' i)]
  apply Finset.sum_le_sum
  intro i _
  let X (t : ℝ) := ∫ v, M.alloc (Function.update v i t) i ∂profileLaw F
  let P (t : ℝ) := ∫ v, M.pay (Function.update v i t) i ∂profileLaw F
  have hMeas := (measurable_pi_apply i).comp hmA
  have hxi (t : ℝ) : Integrable (fun v => M.alloc (Function.update v i t) i) (profileLaw F) :=
    Integrable.of_bound (hMeas.comp measurable_update_left).aestronglyMeasurable 1
      (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (ha _ _).1]; exact (ha _ _).2)
  have hX (t : ℝ) : 0 ≤ X t ∧ X t ≤ 1 := by
    refine ⟨integral_nonneg (fun _ => (ha _ _).1),?_⟩
    simpa using integral_mono (hxi t) (integrable_const (μ:=profileLaw F) (1:ℝ)) (fun v => (ha _ _).2)
  have hu (t v : ℝ) : interimUtility F M i t v = t*X v - P v := by
    rw [interimUtility,integral_sub ((hxi v).const_mul _) (hip i v),integral_const_mul]
  have hIC (t v : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v) : t*X v-P v ≤ t*X t-P t := by
    simpa only [hu] using hic i t v ht hv
  have hIR : P 0 ≤ 0 := by simpa [hu] using hir i 0 le_rfl
  obtain ⟨hipr,heqr⟩ := resample_integral F i _ (hip' i)
  change Integrable P (F i : Measure ℝ) at hipr
  change (∫ t, P t ∂(F i : Measure ℝ)) = _ at heqr
  rw [hF] at hipr heqr
  have hh := triangle_pay (r i) (q i) (hr i) (hq0 i) (hq1 i) X P (fun t _ => hX t) hIC hIR hipr
  rw [← heqr]
  apply hh.trans
  by_cases hz : q i = 0
  · simp [H,hz]
  have hq : 0 < q i := lt_of_le_of_ne (hq0 _) (Ne.symm hz)
  have hn : i ∉ H := by simp [H,hz]
  rw [if_neg hz,if_neg hn]
  let g (v : Fin n → ℝ) := if p i ≤ v i then p i*M.alloc v i else 0
  have hmg : Measurable g := Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i)) (hMeas.const_mul _) measurable_const
  have hig : Integrable g (profileLaw F) := Integrable.of_bound hmg.aestronglyMeasurable (p i) (.of_forall fun v => by
    dsimp [g]; split_ifs
    · rw [abs_of_nonneg (mul_nonneg (hp _) (ha _ _).1)]
      exact mul_le_of_le_one_right (hp _) (ha _ _).2
    · simpa using hp i)
  obtain ⟨higr,hge⟩ := resample_integral F i g hig
  let G (t : ℝ) := if p i ≤ t then p i*X t else 0
  have hG : (fun t => ∫ v, g (Function.update v i t) ∂profileLaw F) = G := by
    funext t
    dsimp [g,G]; simp only [Function.update_self]; split_ifs
    · rw [integral_const_mul]
    · simp
  rw [hG,hF] at higr hge
  change _ ≤ ∫ v, g v ∂profileLaw F
  rw [← hge]
  have hle : ENNReal.ofReal (q i) • Measure.dirac (p i) ≤ triLaw (r i) (q i) := by
    rw [triLaw,if_neg hz]; intro s; rw [Measure.add_apply]; exact le_add_self
  have hgpos (t : ℝ) : 0 ≤ G t := by dsimp [G]; split_ifs <;> simp [mul_nonneg (hp _) (hX _).1]
  have h := integral_mono_measure hle (.of_forall hgpos) higr
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hq.le,smul_eq_mul] at h
  have he : q i*p i = r i := by dsimp [p]; field_simp
  simpa only [G,if_pos le_rfl,←mul_assoc,he,p] using h
