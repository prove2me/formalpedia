-- Prove2me | solution 1 for AnonPricingLarge.single_portfolio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:31:22.110665+00:00
-- url     : https://prove2.me/submissions/1460cb60-b5d5-4c8d-b74a-de9dc9811240

import Theorems.hex_72.hex_1c.Thm_AnonPricingLarge_single_unit_series
import Theorems.hex_28.hex_a2.Thm_AnonPricingLarge_lemma_1
import Theorems.hex_f0.hex_6d.Thm_AnonPricingLarge_triangular_positive_parameters
import Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho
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


private lemma hit_value {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (H : Finset (Fin n)) (p : Fin n → ℝ) :
    (profileLaw F).real {v | ∃ i ∈ H, p i ≤ v i} = 1-∏ i ∈ H,(1-(F i : Measure ℝ).real (Ici (p i))) := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  let s (i : Fin n) : Set ℝ := if i ∈ H then Iio (p i) else univ
  have hm i : MeasurableSet (s i) := by dsimp [s]; split <;> measurability
  have he : {v : Fin n → ℝ | ∃ i ∈ H, p i ≤ v i} = (Set.pi univ s)ᶜ := by
    ext v; simp [s,Classical.not_forall]
  rw [he,measureReal_compl (MeasurableSet.pi (Set.to_countable _) (fun i _ => hm i)),probReal_univ]
  congr 1
  rw [Measure.real,profileLaw,Measure.pi_pi,ENNReal.toReal_prod]
  have ht (i : Fin n) : ((F i : Measure ℝ) (s i)).toReal = if i ∈ H then 1-(F i : Measure ℝ).real (Ici (p i)) else 1 := by
    by_cases hi : i ∈ H
    · simp only [s,if_pos hi]; change (F i : Measure ℝ).real (Iio (p i)) = _
      rw [← compl_Ici,measureReal_compl measurableSet_Ici,probReal_univ]
    · simp [s,hi]
  simp_rw [ht]; simp [Finset.prod_ite_mem]

private lemma pprod {ι : Type*} (H : Finset ι) (q : ι → ℝ) (hq : ∀ i ∈ H, q i ≤ 1) :
    (∏ i ∈ H, (1-q i)) ≤ Real.exp (-(∑ i ∈ H, q i)) := by
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_le_prod (fun i hi => sub_nonneg.mpr (hq i hi)) (fun i _ => by linarith [Real.add_one_le_exp (-q i)])

private lemma layer {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∫⁻ x : ℝ in Ioi 0, ENNReal.ofReal (1-Real.exp (-(∑ i ∈ Finset.univ.filter (fun i => x ≤ p i),
      (F i : Measure ℝ).real (Ici (p i)))))) ≤ sppRevenue 1 F p := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  let W (v : Fin n → ℝ) := ∑ i, if eligible p v 1 i then p i else 0
  have hnon v : 0 ≤ W v := Finset.sum_nonneg (fun i _ => by split <;> simp [hp])
  have hm : Measurable W := by
    apply Finset.measurable_fun_sum; intro i _
    exact Measurable.ite (eligible_meas p 1 i) measurable_const measurable_const
  have he : sppRevenue 1 F p = ∫⁻ v, ENNReal.ofReal (W v) ∂profileLaw F := by
    apply lintegral_congr; intro v; dsimp [W]; rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by split <;> simp [hp])]
    apply Finset.sum_congr rfl; intro i _; change (if eligible p v 1 i then _ else _) = ENNReal.ofReal (if eligible p v 1 i then _ else _); split <;> simp
  rw [he,lintegral_eq_lintegral_meas_le _ (.of_forall hnon) hm.aemeasurable]
  apply lintegral_mono; intro x
  let H := Finset.univ.filter (fun i => x ≤ p i)
  have hh := hit_value F H p
  have le := pprod H (fun i => (F i : Measure ℝ).real (Ici (p i))) (fun _ _ => measureReal_le_one)
  apply le_trans (ENNReal.ofReal_le_ofReal (sub_le_sub_left le 1))
  rw [← hh,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply measure_mono
  rintro v ⟨i,hi,hi'⟩
  have hg := greedy 1 p v (fun j => if j=i then 1 else 0) hp (fun j => by split <;> norm_num)
    (by simp) (fun j hj => by split <;> grind)
  simp at hg
  exact (Finset.mem_filter.mp hi).2.trans hg
private lemma sequential_bound {n : ℕ} (k : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (H : Finset (Fin n)) (cap : ℝ) (hcap : 0 ≤ cap)
    (hlo : ∀ i ∉ H, ∀ x : ℝ, cap < x → (F i : Measure ℝ) (Ici x) = 0) :
    SPP k F ≤ (∑ i ∈ H, rStar (F i : Measure ℝ)) + ENNReal.ofReal cap * k := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  apply iSup_le; intro p; apply iSup_le; intro hp
  let pay (i : Fin n) (v : Fin n → ℝ) : ℝ≥0∞ := if eligible p v k i then ENNReal.ofReal (p i) else 0
  let bid (i : Fin n) := (fun v : Fin n → ℝ => v i) ⁻¹' Ici (p i)
  have hm (i) : MeasurableSet (bid i) := measurableSet_Ici.preimage (measurable_pi_apply i)
  have hae : ∀ᵐ v ∂profileLaw F, ∀ i ∉ H, cap < p i → ¬ p i ≤ v i := by
    apply ae_all_iff.2; intro i
    by_cases hi : i ∈ H
    · simp [hi]
    by_cases hpc : cap < p i
    · simp only [hi,hpc,not_false_eq_true,forall_const]
      rw [ae_iff]; simp only [not_not]
      change (Measure.pi (fun i => (F i : Measure ℝ))) ((Function.eval i) ⁻¹' Ici (p i)) = 0
      rw [(measurePreserving_eval (fun i => (F i : Measure ℝ)) i).measure_preimage measurableSet_Ici.nullMeasurableSet]
      exact hlo i hi _ hpc
    · simp [hpc]
  let bnd (i : Fin n) := (bid i).indicator (fun _ => ENNReal.ofReal (p i))
  have hb i : Measurable (bnd i) := measurable_const.indicator (hm i)
  suffices (∫⁻ v, ∑ i, pay i v ∂profileLaw F) ≤ (∑ i ∈ H, rStar (F i : Measure ℝ)) + ENNReal.ofReal cap * k by
    convert! this using 6
  calc
    _ ≤ ∫⁻ v, (∑ i ∈ H, bnd i v) + ENNReal.ofReal cap * k ∂profileLaw F := by
      apply lintegral_mono_ae
      filter_upwards [hae] with v hv
      rw [← H.sum_add_sum_compl (fun i => pay i v)]
      apply add_le_add
      · apply Finset.sum_le_sum
        intro i _
        by_cases hi : eligible p v k i
        · unfold pay bnd
          rw [if_pos hi,indicator_of_mem (show v ∈ bid i from hi.1)]
        · simp [pay,hi]
      · have hh (i : Fin n) (hi : i ∈ Hᶜ) : pay i v ≤ if eligible p v k i then ENNReal.ofReal cap else 0 := by
          by_cases he : eligible p v k i
          · unfold pay
            rw [if_pos he,if_pos he]
            exact ENNReal.ofReal_le_ofReal (le_of_not_gt (fun h => hv i (Finset.mem_compl.mp hi) h he.1))
          · simp [pay,he]
        apply (Finset.sum_le_sum hh).trans
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [mul_comm (ENNReal.ofReal cap)]
        gcongr
        apply le_trans _ (supply_cap p v k)
        apply Finset.card_le_card
        exact Finset.filter_subset_filter _ (Finset.subset_univ _)
    _ = (∑ i ∈ H, revenue (F i : Measure ℝ) (p i)) + ENNReal.ofReal cap * k := by
      rw [lintegral_add_right _ measurable_const,lintegral_finsetSum _ (fun i _ => hb i)]
      simp only [lintegral_const,measure_univ,mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      unfold bnd
      rw [lintegral_indicator (hm i)]
      simp only [lintegral_const,Measure.restrict_apply_univ]
      congr 1
      exact (measurePreserving_eval (fun j => (F j : Measure ℝ)) i).measure_preimage measurableSet_Ici.nullMeasurableSet
    _ ≤ _ := by
      gcongr with i
      exact le_iSup_of_le (p i) (le_iSup_of_le (hp i) le_rfl)

private lemma individual_bound {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    rStar (F i : Measure ℝ) ≤ AP k F := by
  apply iSup_le; intro p; apply iSup_le; intro hp
  apply le_trans _ (le_iSup_of_le p (le_iSup_of_le hp le_rfl) : apRevenue k F p ≤ AP k F)
  unfold revenue saleProb apRevenue
  let B := (Function.eval i : (Fin n → ℝ) → ℝ) ⁻¹' Ici p
  have hm : MeasurableSet B := measurableSet_Ici.preimage (measurable_pi_apply i)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = (profileLaw F) B := (measurePreserving_eval (fun j => (F j : Measure ℝ)) i).measure_preimage measurableSet_Ici.nullMeasurableSet |>.symm
    _ = ∫⁻ v, B.indicator (fun _ => (1:ℝ≥0∞)) v ∂profileLaw F := by rw [lintegral_indicator hm]; simp
    _ ≤ _ := by
      apply lintegral_mono; intro v
      by_cases h : v ∈ B
      · rw [Set.indicator_of_mem h]
        change (1:ℝ≥0∞) ≤ ↑(min k (Finset.univ.filter (fun j => p ≤ v j)).card)
        exact_mod_cast (le_min hk (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩))
      · rw [Set.indicator_of_notMem h]; exact zero_le


private lemma ap_one {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (p : ℝ) (hp : 0 ≤ p) :
    apRevenue 1 F p = ENNReal.ofReal (p*(1-∏ i, (1-(F i : Measure ℝ).real (Ici p)))) := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  let E : Set (Fin n → ℝ) := {v | ∃ i, p ≤ v i}
  have hm : MeasurableSet E := by
    rw [show E = ⋃ i, {v : Fin n → ℝ | p ≤ v i} by ext v; simp [E]]
    exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  have hh : (profileLaw F).real E = 1-∏ i, (1-(F i : Measure ℝ).real (Ici p)) := by simpa [E] using hit_value F Finset.univ (fun _ => p)
  rw [← hh,ENNReal.ofReal_mul hp,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),apRevenue]
  congr 1
  rw [← show (∫⁻ v, E.indicator (fun _ => (1:ℝ≥0∞)) v ∂profileLaw F) = (profileLaw F) E by rw [lintegral_indicator hm]; simp]
  apply lintegral_congr; intro v
  by_cases h : v ∈ E
  · rw [indicator_of_mem h,min_eq_left (Finset.card_pos.mpr (by obtain ⟨i,hi⟩ := h; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩))]
    simp
  · rw [indicator_of_notMem h,Finset.filter_eq_empty_iff.mpr (by intro i _ hi; exact h ⟨i,hi⟩)]; simp

private lemma replicated {n N : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin (n*N), f (finProdFinEquiv.symm i).1) = N*∑ i, f i := by
  rw [(finProdFinEquiv (m:=n) (n:=N)).symm.sum_comp (fun z => f z.1)]
  simp [Fintype.sum_prod_type,← Finset.mul_sum]

private lemma tri_price_data {w v : ℝ} (hw : 0 < w) (hv : 0 < v) :
    let q := w/(w+v)
    let r := v*q
    IsProbabilityMeasure (triLaw r q) ∧ IsValueLaw (triLaw r q) ∧
    QuerySampleRev.Supplement.IsQuasiRegular (triLaw r q) ∧ rStar (triLaw r q) = ENNReal.ofReal r ∧
    (∀ p : ℝ, 0 ≤ p → (triLaw r q).real (Ici p) = if p ≤ v then w/(w+p) else 0) := by
  let q := w/(w+v)
  have hq : 0 < q := div_pos hw (add_pos hw hv)
  have hq' : q < 1 := (div_lt_one (add_pos hw hv)).mpr (by linarith)
  obtain ⟨hprob,hval,htail,hqr,hr⟩ := triangular_positive_parameters (v*q) q (mul_pos hv hq) hq hq'
  refine ⟨hprob,hval,hqr,hr,?_⟩
  intro p hp
  have hh : v*q/(1-q) = w := by dsimp [q]; field_simp [hv.ne']; ring_nf <;> simp [hv.ne']
  have ht := htail p hp; rw [mul_div_cancel_right₀ v hq.ne',hh] at ht
  rw [Measure.real,ht]; split <;> simp [ENNReal.toReal_ofReal,div_nonneg hw.le (add_nonneg hw.le hp)]

private lemma cap_ap {n N : ℕ} (hN : 0 < (N:ℝ)) (w v : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (F : Fin (n*N) → ProbabilityMeasure ℝ)
    (ht : ∀ i p, 0 ≤ p → (F i : Measure ℝ).real (Ici p) =
      if p ≤ v (finProdFinEquiv.symm i).1 then (w (finProdFinEquiv.symm i).1/N)/(w (finProdFinEquiv.symm i).1/N+p) else 0)
    (hR : ∀ p : ℝ, 1 < p → (∑ i ∈ Finset.univ.filter (fun i => p ≤ v i), w i) ≤ RStar 1 p) :
    AP 1 F ≤ 1 := by
  apply iSup_le; intro p; apply iSup_le; intro hp
  rw [ap_one F p hp,← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
  have hf i : 0 ≤ 1-(F i : Measure ℝ).real (Ici p) := sub_nonneg.mpr measureReal_le_one
  by_cases h : p ≤ 1
  · nlinarith [mul_nonneg hp (Finset.prod_nonneg (s:=Finset.univ) (fun j _ => hf j))]
  have hp₁ := lt_of_not_ge h
  have hp₀ : 0 < p := by linarith
  let g i := if p ≤ v i then w i/N/p else 0
  have hb i : Real.exp (-(g (finProdFinEquiv.symm i).1)) ≤ 1-(F i : Measure ℝ).real (Ici p) := by
    rw [ht i p hp]; dsimp [g]; split
    · let z := w (finProdFinEquiv.symm i).1/N
      have hz : 0 < z := div_pos (hw _) hN
      change Real.exp (-(z/p)) ≤ 1-z/(z+p)
      rw [Real.exp_neg,inv_eq_one_div]
      have he := one_div_le_one_div_of_le (show 0 < z/p+1 by positivity) (Real.add_one_le_exp (z/p))
      apply he.trans; apply le_of_eq; field_simp; ring
    · simp
  have hprod := Finset.prod_le_prod (s:=Finset.univ) (fun i _ => (Real.exp_pos _).le) (fun i _ => hb i)
  rw [← Real.exp_sum,Finset.sum_neg_distrib,replicated g] at hprod
  have he : (N:ℝ)*(∑ i, g i) = (∑ i ∈ Finset.univ.filter (fun i => p ≤ v i), w i)/p := by
    rw [Finset.sum_filter,Finset.sum_div]; simp only [g,Finset.mul_sum]; apply Finset.sum_congr rfl
    intro i _; split <;> simp [hN.ne',div_eq_mul_inv,mul_left_comm,mul_assoc]
  rw [he] at hprod
  have hs := hR p hp₁
  have hR' := (single_unit_series p hp₁).2.1
  rw [hR'] at hs
  have hlog : 1-1/p ≤ Real.exp (-((∑ i ∈ Finset.univ.filter (fun i => p ≤ v i), w i)/p)) := by
    rw [← Real.exp_log (show 0 < 1-1/p by rw [sub_pos,div_lt_one hp₀]; exact hp₁)]
    apply Real.exp_le_exp.mpr
    have hh := (div_le_div_iff_of_pos_right hp₀).mpr hs
    field_simp [hp₀.ne'] at hh ⊢
    linarith
  have hh := mul_le_mul_of_nonneg_left (hlog.trans hprod) hp
  field_simp [hp₀.ne'] at hh
  linarith

private lemma thin_exp {d x : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    d*(1-Real.exp (-x)) ≤ 1-Real.exp (-(d*x)) := by
  have h := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ 0) hd (sub_nonneg.mpr hd') (by ring : d+(1-d)=1)
  simp [smul_eq_mul] at h
  linarith


theorem solution {n : ℕ} (hn : 0 < n) (w v : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (hR : ∀ p : ℝ, 1 < p → (∑ i ∈ Finset.univ.filter (fun i => p ≤ v i), w i) ≤ RStar 1 p)
    (L : ℝ) (hL : 0 < L)
    (hval : ENNReal.ofReal L ≤ ∫⁻ x : ℝ in Ioi 0, ENNReal.ofReal
      (1-Real.exp (-(∑ i ∈ Finset.univ.filter (fun i => x ≤ v i), w i/v i)))) :
    ENNReal.ofReal L ≤ rho 1 := by
  classical
  apply le_iInf; intro ε; apply le_iInf; rintro ⟨hε,_⟩
  suffices h : ∀ d : ℝ, 0 < d → d < 1 → ENNReal.ofReal (d*L) ≤ worstRatio 1 ε by
    have hc : ContinuousAt (fun d => ENNReal.ofReal (d*L)) 1 :=
      ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_id.mul continuousAt_const)
    apply le_of_tendsto (by simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ))))
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with d hd hd₀
    exact h d hd₀ hd
  intro d hd hd'
  have hsmall (i : Fin n) : ∀ᶠ N : ℕ in atTop, w i/N < min (ε*(d*L)) ((1-d)*v i/d) := by
    apply (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually_lt_const
    exact lt_min (by positivity) (div_pos (mul_pos (sub_pos.mpr hd') (hv i)) hd)
  obtain ⟨N,hN,hsm⟩ := ((eventually_gt_atTop 0).and (Filter.eventually_all.mpr hsmall)).exists
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  let idx := fun (j : Fin (n*N)) => (finProdFinEquiv.symm j).1
  let u := fun i => w i/N
  let q := fun j => u (idx j)/(u (idx j)+v (idx j))
  let r := fun j => v (idx j)*q j
  have hu i : 0 < u i := div_pos (hw i) hN'
  have hq j : 0 < q j := div_pos (hu _) (add_pos (hu _) (hv _))
  have hq' j : q j < 1 := by dsimp [q]; rw [div_lt_one (add_pos (hu _) (hv _))]; linarith [hv (idx j)]
  have hr j : 0 < r j := mul_pos (hv _) (hq _)
  let F (j : Fin (n*N)) : ProbabilityMeasure ℝ := ⟨triLaw (r j) (q j),(tri_price_data (hu (idx j)) (hv (idx j))).1⟩
  have hdata j := tri_price_data (hu (idx j)) (hv (idx j))
  have ht j p (hp : 0 ≤ p) : (F j : Measure ℝ).real (Ici p) = if p ≤ v (idx j) then u (idx j)/(u (idx j)+p) else 0 := (hdata j).2.2.2.2 p hp
  have hrev j : rStar (F j : Measure ℝ) = ENNReal.ofReal (r j) := (hdata j).2.2.2.1
  have hAP := cap_ap hN' w v hw F ht hR
  have hopt := lemma_1 1 le_rfl (n*N) F r q hr (fun j => (hq j).le) (fun j => (hq' j).le) (fun _ => rfl)
  have htopt : OPT 1 F < ⊤ := by
    rw [hopt]
    have h := sequential_bound 1 F Finset.univ 0 le_rfl (by simp)
    exact lt_of_le_of_lt h (by simp [hrev,ENNReal.sum_ne_top])
  let sumq (x : ℝ) := ∑ i ∈ Finset.univ.filter (fun i => x ≤ v i), w i/v i
  have hmean (x : ℝ) : d*sumq x ≤ ∑ j ∈ Finset.univ.filter (fun j => x ≤ v (idx j)), (F j : Measure ℝ).real (Ici (v (idx j))) := by
    have hz j : (F j : Measure ℝ).real (Ici (v (idx j))) = q j := by rw [ht j _ (hv _).le,if_pos le_rfl]
    simp_rw [hz]
    rw [Finset.sum_filter]
    change _ ≤ ∑ j : Fin (n*N), (fun i => if x ≤ v i then u i/(u i+v i) else 0) (finProdFinEquiv.symm j).1
    rw [replicated (N:=N) (fun i => if x ≤ v i then u i/(u i+v i) else 0),Finset.mul_sum]; simp only [sumq,Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _; split
    · have hh := (lt_div_iff₀ hd).mp ((hsm i).trans_le (min_le_right _ _))
      have he : (N:ℝ)*u i = w i := by dsimp [u]; field_simp
      rw [← mul_div_assoc,← mul_div_assoc,he,div_le_div_iff₀ (hv i) (add_pos (hu i) (hv i))]
      nlinarith only [mul_le_mul_of_nonneg_left hh.le (hw i).le]
    · simp
  have hoptL : ENNReal.ofReal (d*L) ≤ OPT 1 F := by
    rw [hopt,ENNReal.ofReal_mul hd.le]
    apply le_trans (mul_le_mul_of_nonneg_left hval zero_le)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hb : sppRevenue 1 F (fun j => v (idx j)) ≤ SPP 1 F := by
      apply le_iSup_of_le (fun j => v (idx j)); apply le_iSup_of_le (show ∀ j, 0 ≤ v (idx j) from fun _ => (hv _).le); rfl
    apply le_trans _ ((layer F (fun j => v (idx j)) (fun j => (hv _).le)).trans hb)
    apply lintegral_mono; intro x
    dsimp only
    rw [← ENNReal.ofReal_mul hd.le]
    apply ENNReal.ofReal_le_ofReal
    exact (thin_exp (x:=sumq x) hd.le hd'.le).trans (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (hmean x))) _)
  have hl : IsEpsLarge 1 ε F := by
    intro j; rw [hrev]
    apply le_trans _ (mul_le_mul_of_nonneg_left hoptL zero_le)
    rw [← ENNReal.ofReal_mul hε.le]; apply ENNReal.ofReal_le_ofReal
    apply le_trans _ ((hsm (idx j)).le.trans (min_le_left _ _))
    dsimp [r,q]; rw [← mul_div_assoc,div_le_iff₀ (add_pos (hu _) (hv _))]
    nlinarith [sq_nonneg (u (idx j))]
  let j₀ : Fin (n*N) := ⟨0,Nat.mul_pos hn hN⟩
  have hpos : 0 < AP 1 F := (show 0 < rStar (F j₀ : Measure ℝ) by rw [hrev]; exact ENNReal.ofReal_pos.mpr (hr _)).trans_le (individual_bound F 1 le_rfl j₀)
  apply hoptL.trans
  calc
    OPT 1 F = OPT 1 F/1 := (div_one _).symm
    _ ≤ OPT 1 F/AP 1 F := ENNReal.div_le_div_left hAP _
    _ ≤ worstRatio 1 ε := le_iSup_of_le (n*N) (le_iSup_of_le F (le_iSup_of_le ⟨fun j => (hdata j).2.1,fun j => (hdata j).2.2.1,hl,hpos,htopt⟩ le_rfl))
