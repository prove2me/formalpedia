-- Prove2me | solution 1 for ConvBoundsQA.upper_me
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:00:28.420271+00:00
-- url     : https://prove2.me/submissions/a019393b-9674-4e89-ac7d-90fd5546c67a

import Mathlib
import Definitions.hex_c1.hex_85.Def_ConvBoundsQA_qPlus
import Definitions.hex_f2.hex_c1.Def_ConvBoundsQA_Lam
import Definitions.hex_ca.hex_02.Def_ConvBoundsQA_LowerME

open MeasureTheory Filter Topology

open ConvBoundsQA

lemma cb_exists_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v) :
    ∃ a : ℝ, μ (Set.Iic a) < ENNReal.ofReal v := by
  have h := ProbabilityTheory.tendsto_cdf_atBot μ
  have : ∀ᶠ x in atBot, ProbabilityTheory.cdf μ x < v := h.eventually (gt_mem_nhds hv)
  obtain ⟨x, hx⟩ := this.exists
  refine ⟨x, ?_⟩
  rw [← ProbabilityTheory.ofReal_cdf μ x]
  exact (ENNReal.ofReal_lt_ofReal_iff hv).mpr hx

lemma cb_exists_gt (μ : Measure ℝ) [IsProbabilityMeasure μ] {v : ℝ} (hv : v < 1) :
    ∃ b : ℝ, ENNReal.ofReal v < μ (Set.Iic b) := by
  have h := ProbabilityTheory.tendsto_cdf_atTop μ
  have h1 : ∀ᶠ x in atTop, v < ProbabilityTheory.cdf μ x := h.eventually (lt_mem_nhds hv)
  have h2 : ∀ᶠ x in atTop, 0 < ProbabilityTheory.cdf μ x := h.eventually (lt_mem_nhds one_pos)
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  refine ⟨x, ?_⟩
  rw [← ProbabilityTheory.ofReal_cdf μ x]
  exact (ENNReal.ofReal_lt_ofReal_iff hx2).mpr hx1

/-- lower bound for qPlus from a point with small cdf -/
lemma cb_le_qPlus (μ : Measure ℝ) {v : ℝ} {a : ℝ} (ha : μ (Set.Iic a) ≤ ENNReal.ofReal v) :
    (a : EReal) ≤ qPlus v μ := by
  unfold qPlus
  apply le_sInf
  rintro _ ⟨x, hx, rfl⟩
  rw [EReal.coe_le_coe_iff]
  by_contra hc
  push Not at hc
  exact absurd (lt_of_lt_of_le hx ((measure_mono (Set.Iic_subset_Iic.mpr hc.le)).trans ha)) (lt_irrefl _)

lemma cb_qPlus_le (μ : Measure ℝ) {v : ℝ} {b : ℝ} (hb : ENNReal.ofReal v < μ (Set.Iic b)) :
    qPlus v μ ≤ (b : EReal) := by
  unfold qPlus
  exact sInf_le ⟨b, hb, rfl⟩

lemma cb_le_qMinus (μ : Measure ℝ) {v : ℝ} {a : ℝ} (ha : μ (Set.Iic a) < ENNReal.ofReal v) :
    (a : EReal) ≤ qMinus v μ := by
  unfold qMinus
  apply le_sInf
  rintro _ ⟨x, hx, rfl⟩
  rw [EReal.coe_le_coe_iff]
  by_contra hc
  push Not at hc
  exact absurd (lt_of_le_of_lt (hx.trans (measure_mono (Set.Iic_subset_Iic.mpr hc.le))) ha) (lt_irrefl _)

lemma lme_null_above (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ {x : ℝ | qMinus 1 μ < (x : EReal)} = 0 := by
  apply measure_mono_null (t := ⋃ q : {q : ℚ // 1 ≤ μ (Set.Iic (q : ℝ))}, Set.Ioi ((q : ℚ) : ℝ))
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    unfold qMinus at hx
    obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := sInf_lt_iff.mp hx
    rw [EReal.coe_lt_coe_iff] at hyx
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hyx
    have hy' : ENNReal.ofReal 1 ≤ μ (Set.Iic y) := hy
    rw [ENNReal.ofReal_one] at hy'
    exact Set.mem_iUnion.mpr ⟨⟨q, hy'.trans (measure_mono (Set.Iic_subset_Iic.mpr hq1.le))⟩, hq2⟩
  · apply measure_iUnion_null
    intro q
    rw [← Set.compl_Iic, prob_compl_eq_zero_iff measurableSet_Iic]
    exact le_antisymm prob_le_one q.2

lemma lme_null_below (μ : Measure ℝ) :
    μ {x : ℝ | (x : EReal) < qPlus 0 μ} = 0 := by
  apply measure_mono_null (t := ⋃ q : {q : ℚ // μ (Set.Iic (q : ℝ)) = 0}, Set.Iic ((q : ℚ) : ℝ))
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    obtain ⟨d, hd1, hd2⟩ := EReal.lt_iff_exists_real_btwn.mp hx
    rw [EReal.coe_lt_coe_iff] at hd1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hd1
    have hq0 : μ (Set.Iic (q : ℝ)) = 0 := by
      by_contra hne
      have hmem : (q : ℝ) ∈ {x : ℝ | ENNReal.ofReal 0 < μ (Set.Iic x)} := by
        show ENNReal.ofReal 0 < μ (Set.Iic (q : ℝ))
        rw [ENNReal.ofReal_zero]
        exact pos_iff_ne_zero.mpr hne
      have hle : qPlus 0 μ ≤ ((q : ℝ) : EReal) := sInf_le ⟨_, hmem, rfl⟩
      have : ((q : ℝ) : EReal) < (d : EReal) := EReal.coe_lt_coe_iff.mpr hq2
      exact absurd (lt_of_lt_of_le hd2 hle) (not_lt.mpr this.le)
    exact Set.mem_iUnion.mpr ⟨⟨q, hq0⟩, hq1.le⟩
  · apply measure_iUnion_null
    intro q
    exact q.2

lemma ume_exists {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∑ i, μ i {x : ℝ | qPlus 0 (μ i) ≤ (x : EReal) ∧ (x : EReal) < qMinus 1 (μ i)} ≤ 1) :
    ∃ π ∈ Gam μ, UpperME μ π := by
  classical
  set e : Fin n → EReal := fun i => qMinus 1 (μ i) with he
  set e' : Fin n → ℝ := fun i => (e i).toReal with he'
  set B : Fin n → Set ℝ := fun i => {x : ℝ | (x : EReal) < e i} with hBdef
  have hB : ∀ i, MeasurableSet (B i) := fun i =>
    measurableSet_lt measurable_coe_real_ereal measurable_const
  set p : Fin n → ENNReal := fun i => μ i (B i) with hpdef
  have hp : ∑ i, p i ≤ 1 := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
    have hsub : B i ⊆ {x : ℝ | qPlus 0 (μ i) ≤ (x : EReal) ∧ (x : EReal) < qMinus 1 (μ i)} ∪
        {x : ℝ | (x : EReal) < qPlus 0 (μ i)} := by
      intro x hx
      by_cases hc : qPlus 0 (μ i) ≤ (x : EReal)
      · left; exact ⟨hc, hx⟩
      · right; exact not_le.mp hc
    calc p i ≤ μ i (_ ∪ _) := measure_mono hsub
      _ ≤ μ i _ + μ i _ := measure_union_le _ _
      _ = _ := by rw [lme_null_below, add_zero]
  have hZ : ∀ i, μ i {x : ℝ | e i < (x : EReal)} = 0 := fun i => lme_null_above (μ i)
  have hconc : ∀ i (s : Set ℝ), MeasurableSet s →
      μ i (s \ B i) = (1 - p i) * s.indicator 1 (e' i) := by
    intro i s hs
    have hkey : ∀ x : ℝ, x ∉ B i → x ≠ e' i → e i < (x : EReal) := by
      intro x hx hne
      have hle : e i ≤ (x : EReal) := not_lt.mp hx
      refine lt_of_le_of_ne hle ?_
      intro heq
      apply hne
      show x = (e i).toReal
      rw [heq, EReal.toReal_coe]
    by_cases hmem : e' i ∈ s
    · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      have h1 : μ i (B i)ᶜ = 1 - p i := prob_compl_eq_one_sub (hB i)
      rw [← h1]
      apply le_antisymm (measure_mono (fun x hx => hx.2))
      have hsub : (B i)ᶜ ⊆ (s \ B i) ∪ {x : ℝ | e i < (x : EReal)} := by
        intro x hx
        by_cases hxs : x ∈ s
        · left; exact ⟨hxs, hx⟩
        · right; exact hkey x hx (fun h => hxs (h ▸ hmem))
      calc μ i (B i)ᶜ ≤ μ i (_ ∪ _) := measure_mono hsub
        _ ≤ μ i _ + μ i _ := measure_union_le _ _
        _ = _ := by rw [hZ i, add_zero]
    · rw [Set.indicator_of_notMem hmem, mul_zero]
      apply measure_mono_null _ (hZ i)
      intro x hx
      exact hkey x hx.2 (fun h => hmem (h ▸ hx.1))
  set π : Measure (Fin n → ℝ) :=
    ∑ i, ((μ i).restrict (B i)).map (fun x => Function.update e' i x) +
      (1 - ∑ i, p i) • Measure.dirac e' with hπ
  have hupd : ∀ i, Measurable (fun x : ℝ => Function.update e' i x) := fun i =>
    measurable_update e'
  have hπapp : ∀ T, MeasurableSet T → π T =
      ∑ i, μ i ((fun x => Function.update e' i x) ⁻¹' T ∩ B i) +
        (1 - ∑ i, p i) * T.indicator 1 e' := by
    intro T hT
    rw [hπ, Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      Measure.dirac_apply' _ hT, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_apply (hupd i) hT, Measure.restrict_apply ((hupd i) hT)]
  refine ⟨π, ⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [hπapp _ MeasurableSet.univ]
    simp only [Set.preimage_univ, Set.univ_inter, Set.indicator_univ, Pi.one_apply, mul_one]
    exact add_tsub_cancel_of_le hp
  · intro j
    ext s hs
    rw [Measure.map_apply (measurable_pi_apply j) hs, hπapp _ ((measurable_pi_apply j) hs)]
    have hterm : ∀ i, μ i ((fun x => Function.update e' i x) ⁻¹'
        ((fun x : Fin n → ℝ => x j) ⁻¹' s) ∩ B i) =
        if i = j then μ j (s ∩ B j) else p i * s.indicator 1 (e' j) := by
      intro i
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        congr 1
        ext x
        simp
      · rw [if_neg hij]
        by_cases hmem : e' j ∈ s
        · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          congr 1
          ext x
          simp [Function.update_of_ne (Ne.symm hij), hmem]
        · rw [Set.indicator_of_notMem hmem, mul_zero]
          apply measure_mono_null (t := ∅) _ measure_empty
          intro x hx
          have hx1 := hx.1
          simp only [Set.mem_preimage, Function.update_of_ne (Ne.symm hij)] at hx1
          exact hmem hx1
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      if_pos rfl]
    have htail : ∑ i ∈ Finset.univ.erase j, (if i = j then μ j (s ∩ B j) else
        p i * s.indicator 1 (e' j)) = (∑ i ∈ Finset.univ.erase j, p i) * s.indicator 1 (e' j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_neg (Finset.ne_of_mem_erase hi)]
    have hind : ((fun f : Fin n → ℝ => f j) ⁻¹' s).indicator (1 : (Fin n → ℝ) → ENNReal) e' =
        s.indicator 1 (e' j) := by
      by_cases hm : e' j ∈ s <;> simp [Set.indicator, hm]
    rw [htail, ← measure_inter_add_sdiff s (hB j), hconc j s hs, add_assoc, hind, ← add_mul]
    congr 2
    have hsplit : ∑ i, p i = p j + ∑ i ∈ Finset.univ.erase j, p i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    rw [hsplit] at hp ⊢
    apply ENNReal.eq_sub_of_add_eq (measure_ne_top _ _)
    rw [add_right_comm, add_comm _ (p j)]
    exact add_tsub_cancel_of_le hp
  · intro i j hij
    set T : Set (Fin n → ℝ) := {x | ((x i : ℝ) : EReal) < e i ∧ ((x j : ℝ) : EReal) < e j} with hTdef
    have hT : MeasurableSet T :=
      (measurableSet_lt (measurable_coe_real_ereal.comp (measurable_pi_apply i)) measurable_const).inter
        (measurableSet_lt (measurable_coe_real_ereal.comp (measurable_pi_apply j)) measurable_const)
    show π T = 0
    rw [hπapp _ hT]
    have hH : ∀ k, (e' k : EReal) < e k → p k = 1 := by
      intro k hk
      have hbot : e k = ⊤ := by
        by_contra hne
        have hnt : e k ≠ ⊥ := fun h => by rw [h] at hk; exact not_lt_bot hk
        have : ((e' k : ℝ) : EReal) = e k := EReal.coe_toReal hne hnt
        rw [this] at hk
        exact lt_irrefl _ hk
      show μ k (B k) = 1
      have : B k = Set.univ := by
        ext x
        simp only [hBdef, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [hbot]
        exact EReal.coe_lt_top x
      rw [this, measure_univ]
    have hpz : ∀ k l, k ≠ l → p k = 1 → p l = 0 := by
      intro k l hkl hk1
      have : p k + p l ≤ 1 := le_trans (by
        rw [← Finset.sum_pair hkl]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)) hp
      rw [hk1] at this
      by_contra hne
      exact absurd this (not_le.mpr (ENNReal.lt_add_right ENNReal.one_ne_top hne))
    have hsum1 : ∀ k, p k = 1 → 1 - ∑ i, p i = 0 := by
      intro k hk
      rw [tsub_eq_zero_iff_le, ← hk]
      exact Finset.single_le_sum (fun _ _ => by simp) (Finset.mem_univ k)
    have hterm0 : ∀ c, (∀ x : Fin n → ℝ, x ∈ T → ((x c : ℝ) : EReal) < e c) → ∀ k, k ≠ c →
        μ k ((fun x => Function.update e' k x) ⁻¹' T ∩ B k) = 0 := by
      intro c hc k hkc
      by_cases hlt : (e' c : EReal) < e c
      · have : p k = 0 := hpz c k (Ne.symm hkc) (hH c hlt)
        exact measure_mono_null Set.inter_subset_right this
      · apply measure_mono_null (t := ∅) _ measure_empty
        intro x hx
        have := hc _ hx.1
        rw [Function.update_of_ne (Ne.symm hkc)] at this
        exact hlt this
    have hs0 : ∑ k, μ k ((fun x => Function.update e' k x) ⁻¹' T ∩ B k) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : k = i
      · exact hterm0 j (fun x hx => hx.2) k (by rw [hki]; exact hij)
      · exact hterm0 i (fun x hx => hx.1) k hki
    rw [hs0, zero_add]
    by_cases hlt : (e' i : EReal) < e i
    · rw [hsum1 i (hH i hlt), zero_mul]
    · have : e' ∉ T := fun hmem => hlt hmem.1
      rw [Set.indicator_of_notMem this, mul_zero]

lemma ume_coe_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ((∑ j ∈ S, f j : ℝ) : EReal) = ∑ j ∈ S, (f j : EReal) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

lemma ume_sum_ne_bot {ι : Type*} (S : Finset ι) (f : ι → EReal) (hf : ∀ j ∈ S, f j ≠ ⊥) :
    ∑ j ∈ S, f j ≠ ⊥ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr ⟨hf a (Finset.mem_insert_self a S),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))⟩

lemma ume_qMinus_ne_bot (μ : Measure ℝ) [IsProbabilityMeasure μ] : qMinus 1 μ ≠ ⊥ := by
  obtain ⟨a, ha⟩ := cb_exists_lt μ (show (0 : ℝ) < 1 by norm_num)
  have := cb_le_qMinus μ ha
  intro h
  rw [h] at this
  exact absurd this (not_le.mpr (EReal.bot_lt_coe a))

lemma ume_b {n : ℕ} (hn : 0 < n) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (π : Measure (Fin n → ℝ)) (hπ : π ∈ Gam μ) (hME : UpperME μ π) :
    qPlus 0 (aggLaw π) = ⨅ i, (qPlus 0 (μ i) + ∑ j ∈ Finset.univ.erase i, qMinus 1 (μ j)) := by
  classical
  obtain ⟨hprob, hm⟩ := hπ
  have hsumm : Measurable (fun x : Fin n → ℝ => ∑ i, x i) :=
    Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hagg : ∀ z : ℝ, aggLaw π (Set.Iic z) = π {ω | ∑ i, ω i ≤ z} := by
    intro z
    unfold aggLaw
    rw [Measure.map_apply hsumm measurableSet_Iic]
    rfl
  have hlow : ∀ i, ∀ᵐ ω ∂π, qPlus 0 (μ i) ≤ ((ω i : ℝ) : EReal) := by
    intro i
    rw [ae_iff]
    have this : π ((fun x : Fin n → ℝ => x i) ⁻¹' {x : ℝ | (x : EReal) < qPlus 0 (μ i)}) = 0 := by
      rw [← Measure.map_apply (measurable_pi_apply i)
        (measurableSet_lt measurable_coe_real_ereal measurable_const), hm i]
      exact lme_null_below (μ i)
    refine measure_mono_null ?_ this
    intro ω hω
    exact not_le.mp hω
  have hupp : ∀ i, ∀ᵐ ω ∂π, ((ω i : ℝ) : EReal) ≤ qMinus 1 (μ i) := by
    intro i
    rw [ae_iff]
    have this : π ((fun x : Fin n → ℝ => x i) ⁻¹' {x : ℝ | qMinus 1 (μ i) < (x : EReal)}) = 0 := by
      rw [← Measure.map_apply (measurable_pi_apply i)
        (measurableSet_lt measurable_const measurable_coe_real_ereal), hm i]
      exact lme_null_above (μ i)
    refine measure_mono_null ?_ this
    intro ω hω
    exact not_le.mp hω
  have hme : ∀ i j, i ≠ j → ∀ᵐ ω ∂π,
      ¬ (((ω i : ℝ) : EReal) < qMinus 1 (μ i) ∧ ((ω j : ℝ) : EReal) < qMinus 1 (μ j)) := by
    intro i j hij
    rw [ae_iff]
    refine measure_mono_null ?_ (hME i j hij)
    intro ω hω
    exact not_not.mp hω
  apply le_antisymm
  · apply le_iInf
    intro i
    by_cases htop : ∃ j, j ≠ i ∧ qMinus 1 (μ j) = ⊤
    · obtain ⟨j, hji, hj⟩ := htop
      -- e_i ≠ ⊥
      have hnull : μ i {x : ℝ | (x : EReal) < qMinus 1 (μ i)} = 0 := by
        have hpre : μ i {x : ℝ | (x : EReal) < qMinus 1 (μ i)} =
            π ((fun x : Fin n → ℝ => x i) ⁻¹' {x : ℝ | (x : EReal) < qMinus 1 (μ i)}) := by
          rw [← Measure.map_apply (measurable_pi_apply i)
            (measurableSet_lt measurable_coe_real_ereal measurable_const), hm i]
        rw [hpre]
        refine measure_mono_null ?_ (hME i j (Ne.symm hji))
        intro ω hω
        refine ⟨hω, ?_⟩
        rw [hj]
        exact EReal.coe_lt_top _
      have hsi : ⊥ < qMinus 1 (μ i) := bot_lt_iff_ne_bot.mpr (ume_qMinus_ne_bot (μ i))
      obtain ⟨a, -, ha⟩ := EReal.lt_iff_exists_real_btwn.mp hsi
      have hFa : μ i (Set.Iic a) ≤ ENNReal.ofReal 0 := by
        rw [ENNReal.ofReal_zero, ← hnull]
        apply measure_mono
        intro x hx
        exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hx) ha
      have hei : qPlus 0 (μ i) ≠ ⊥ := by
        have := cb_le_qPlus (μ i) hFa
        intro h
        rw [h] at this
        exact absurd this (not_le.mpr (EReal.bot_lt_coe a))
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hjmem, hj,
        EReal.top_add_of_ne_bot (ume_sum_ne_bot _ _ (fun k _ => ume_qMinus_ne_bot (μ k))),
        EReal.add_top_of_ne_bot hei]
      exact le_top
    · push Not at htop
      set s' : Fin n → ℝ := fun j => (qMinus 1 (μ j)).toReal with hs'
      have hs : ∀ j, j ≠ i → qMinus 1 (μ j) = ((s' j : ℝ) : EReal) := fun j hj =>
        (EReal.coe_toReal (htop j hj) (ume_qMinus_ne_bot (μ j))).symm
      have hsumeq : ∑ j ∈ Finset.univ.erase i, qMinus 1 (μ j) =
          ((∑ j ∈ Finset.univ.erase i, s' j : ℝ) : EReal) := by
        rw [ume_coe_sum]
        exact Finset.sum_congr rfl (fun j hj => hs j (Finset.ne_of_mem_erase hj))
      rw [hsumeq]
      set c : ℝ := ∑ j ∈ Finset.univ.erase i, s' j with hc
      by_contra hcon
      push Not at hcon
      obtain ⟨z, hz1, hz2⟩ := EReal.lt_iff_exists_real_btwn.mp hcon
      have hlt : qPlus 0 (μ i) < ((z - c : ℝ) : EReal) := by
        revert hz1
        generalize qPlus 0 (μ i) = E
        intro hz1
        induction E with
        | bot => exact EReal.bot_lt_coe _
        | top => rw [EReal.top_add_coe] at hz1; exact absurd hz1 (not_lt.mpr le_top)
        | coe r =>
          rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hz1
          rw [EReal.coe_lt_coe_iff]; linarith
      unfold qPlus at hlt
      obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀z⟩ := sInf_lt_iff.mp hlt
      rw [EReal.coe_lt_coe_iff] at hx₀z
      have hx₀' : ENNReal.ofReal 0 < μ i (Set.Iic x₀) := hx₀
      rw [← hm i, Measure.map_apply (measurable_pi_apply i) measurableSet_Iic] at hx₀'
      have hle : π ((fun x : Fin n → ℝ => x i) ⁻¹' Set.Iic x₀) ≤ π {ω | ∑ k, ω k ≤ z} := by
        apply measure_mono_ae
        have hall : ∀ᵐ ω ∂π, ∀ k, ((ω k : ℝ) : EReal) ≤ qMinus 1 (μ k) := ae_all_iff.mpr hupp
        filter_upwards [hall] with ω hω hmem
        have hmem' : ω i ≤ x₀ := hmem
        show ∑ k, ω k ≤ z
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have : ∑ k ∈ Finset.univ.erase i, ω k ≤ c := by
          apply Finset.sum_le_sum
          intro k hk
          have := hω k
          rw [hs k (Finset.ne_of_mem_erase hk), EReal.coe_le_coe_iff] at this
          exact this
        linarith
      have hmemz : ENNReal.ofReal 0 < aggLaw π (Set.Iic z) := by
        rw [hagg z]
        exact lt_of_lt_of_le hx₀' hle
      have : qPlus 0 (aggLaw π) ≤ (z : EReal) := sInf_le ⟨z, hmemz, rfl⟩
      exact absurd hz2 (not_lt.mpr this)
  · unfold qPlus
    apply le_sInf
    rintro _ ⟨x, hx, rfl⟩
    have hx' : ENNReal.ofReal 0 < aggLaw π (Set.Iic x) := hx
    rw [ENNReal.ofReal_zero, hagg x] at hx'
    have hall : ∀ᵐ ω ∂π, (∀ k, sInf ((fun x : ℝ => (x : EReal)) ''
        {x : ℝ | ENNReal.ofReal 0 < μ k (Set.Iic x)}) ≤ ((ω k : ℝ) : EReal)) ∧
        (∀ k l, k ≠ l → ¬ (((ω k : ℝ) : EReal) < qMinus 1 (μ k) ∧
          ((ω l : ℝ) : EReal) < qMinus 1 (μ l))) := by
      have h1 : ∀ᵐ ω ∂π, ∀ k, qPlus 0 (μ k) ≤ ((ω k : ℝ) : EReal) := ae_all_iff.mpr hlow
      have h2 : ∀ᵐ ω ∂π, ∀ k l, k ≠ l → ¬ (((ω k : ℝ) : EReal) < qMinus 1 (μ k) ∧
          ((ω l : ℝ) : EReal) < qMinus 1 (μ l)) := by
        rw [ae_all_iff]; intro k
        rw [ae_all_iff]; intro l
        by_cases hkl : k = l
        · exact ae_of_all _ (fun ω h => absurd hkl h)
        · filter_upwards [hme k l hkl] with ω hω _ using hω
      filter_upwards [h1, h2] with ω a b using ⟨a, b⟩
    obtain ⟨ω, hωE, hω1, hω2⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (ne_of_gt hx') (ae_restrict_of_ae hall)
    have hωE' : ∑ k, ω k ≤ x := hωE
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, ∀ j, j ≠ i₀ → qMinus 1 (μ j) ≤ ((ω j : ℝ) : EReal) := by
      by_cases hex : ∃ i, ((ω i : ℝ) : EReal) < qMinus 1 (μ i)
      · obtain ⟨i, hi⟩ := hex
        refine ⟨i, fun j hj => ?_⟩
        by_contra hcon
        exact hω2 i j (Ne.symm hj) ⟨hi, not_le.mp hcon⟩
      · push Not at hex
        exact ⟨⟨0, hn⟩, fun j _ => hex j⟩
    refine iInf_le_of_le i₀ ?_
    calc sInf ((fun x : ℝ => (x : EReal)) '' {x : ℝ | ENNReal.ofReal 0 < μ i₀ (Set.Iic x)}) +
          ∑ j ∈ Finset.univ.erase i₀, qMinus 1 (μ j)
        ≤ ((ω i₀ : ℝ) : EReal) + ∑ j ∈ Finset.univ.erase i₀, ((ω j : ℝ) : EReal) :=
          add_le_add (hω1 i₀) (Finset.sum_le_sum fun j hj => hi₀ j (Finset.ne_of_mem_erase hj))
      _ = ((∑ k, ω k : ℝ) : EReal) := by
          rw [← ume_coe_sum, ← EReal.coe_add, Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      _ ≤ (x : EReal) := EReal.coe_le_coe_iff.mpr hωE'

theorem solution {n : ℕ} (hn : 0 < n) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    (∑ i, μ i {x : ℝ | qPlus 0 (μ i) ≤ (x : EReal) ∧ (x : EReal) < qMinus 1 (μ i)} ≤ 1 →
        ∃ π ∈ Gam μ, UpperME μ π) ∧
      (∀ π ∈ Gam μ, UpperME μ π →
        qPlus 0 (aggLaw π) = ⨅ i, (qPlus 0 (μ i) + ∑ j ∈ Finset.univ.erase i, qMinus 1 (μ j))) :=
  ⟨ume_exists μ, fun π hπ hME => ume_b hn μ π hπ hME⟩
