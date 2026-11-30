-- Prove2me | Definitions.hex_63.hex_f4.Def_SecondBestMatch_LibQ
-- name    : SecondBestMatch_LibQ
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:16:41.358128+00:00
-- url     : https://prove2.me/theorems/63f4f115-c96d-5e04-8273-788b7ab95881
-- title:
--   Quantile-function support library
-- statement:
--   A support library of elementary facts about the quantile functions of a probability law on $\mathbb R$, used throughout the formalization of *Second-Best Gains from Trade in Matching Markets*.
--
--   For a law $F$ the buyer upper-tail quantile is $Q_F(\rho)=\sup\{x : F[x,\infty)\ge\rho\}$ and for a law $G$ the seller lower-tail quantile is $Q_G(\sigma)=\inf\{x : G(-\infty,x]\ge\sigma\}$. The file records that both are Borel measurable, that $Q_F$ is nonincreasing and $Q_G$ nondecreasing on $(0,1)$, the characterisations $x\le Q_F(\rho)\iff \rho\le F[x,\infty)$ and $Q_G(\sigma)\le x\iff\sigma\le G(-\infty,x]$ for $\rho,\sigma\in(0,1)$, left continuity, and the representation property: if $U$ is uniform on $(0,1)$ then $Q_F(U)\sim F$ and $Q_G(U)\sim G$. For laws of nonnegative types with finite mean the quantiles are nonnegative and integrable on $(0,1)$.
--
--   These are the standard facts behind the rank-space representation of Section 4.1 of the paper (p. 13).
--
--   **Formalization Note** The declarations are lemmas (no new definitions); they are extracted from the proofs of the companion mission *A Tight e-Approximation for Gains from Trade in Matching Markets* and live in the namespace `MatchingGFT.TightE.Bridge`.
-- source:
--   Bei–Li–Wu–Zhou, Second-Best Gains from Trade in Matching Markets, arXiv:2609.18724, §4.1 p.13 (rank-space representation)

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_c3.hex_7b.Def_MatchingGFT_TightE_Quantile


open MeasureTheory Set Filter Topology

namespace MatchingGFT.TightE.Bridge.AuxB

/-- Measurability of `ρ ↦ sSup {x | P ρ x}` when the sets shrink as `ρ` grows. -/
theorem meas_sSup_family (P : ℝ → ℝ → Prop) (hP : ∀ ρ ρ' x, ρ ≤ ρ' → P ρ' x → P ρ x) :
    Measurable (fun ρ => sSup {x | P ρ x}) := by
  set S : ℝ → Set ℝ := fun ρ => {x | P ρ x} with hS
  have hmono : ∀ ρ ρ', ρ ≤ ρ' → S ρ' ⊆ S ρ := fun ρ ρ' h x hx => hP ρ ρ' x h hx
  set I : Set ℝ := {ρ | (S ρ).Nonempty ∧ BddAbove (S ρ)} with hI
  have hIoc : I.OrdConnected := by
    refine ⟨fun a ha b hb ρ hρ => ?_⟩
    exact ⟨hb.1.mono (hmono _ _ hρ.2), ha.2.mono (hmono _ _ hρ.1)⟩
  have hoff : ∀ ρ, ρ ∉ I → sSup (S ρ) = 0 := by
    intro ρ hρ
    by_cases hne : (S ρ).Nonempty
    · have : ¬ BddAbove (S ρ) := fun hb => hρ ⟨hne, hb⟩
      exact Real.sSup_of_not_bddAbove this
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Real.sSup_empty
  have hanti : ∀ ρ ∈ I, ∀ ρ' ∈ I, ρ ≤ ρ' → sSup (S ρ') ≤ sSup (S ρ) :=
    fun ρ hρ ρ' hρ' h => csSup_le_csSup hρ.2 hρ'.1 (hmono _ _ h)
  refine measurable_of_Iio fun a => ?_
  have : (fun ρ => sSup {x | P ρ x}) ⁻¹' Iio a =
      {ρ | ρ ∈ I ∧ sSup (S ρ) < a} ∪ (Iᶜ ∩ {_ρ | (0 : ℝ) < a}) := by
    ext ρ
    simp only [mem_preimage, mem_Iio, mem_union, mem_setOf_eq, mem_inter_iff, mem_compl_iff]
    by_cases hρ : ρ ∈ I
    · simp [hρ, hS]
    · simp only [hρ, false_and, not_false_eq_true, true_and, false_or]
      rw [show sSup {x | P ρ x} = sSup (S ρ) from rfl, hoff ρ hρ]
  rw [this]
  refine MeasurableSet.union ?_ ?_
  · refine Set.OrdConnected.measurableSet ⟨fun b hb c hc ρ hρ => ?_⟩
    have hρI : ρ ∈ I := hIoc.out hb.1 hc.1 hρ
    exact ⟨hρI, lt_of_le_of_lt (hanti b hb.1 ρ hρI hρ.1) hb.2⟩
  · exact (hIoc.measurableSet.compl).inter (MeasurableSet.const _)

theorem meas_sInf_family (P : ℝ → ℝ → Prop) (hP : ∀ ρ ρ' x, ρ ≤ ρ' → P ρ' x → P ρ x) :
    Measurable (fun ρ => sInf {x | P ρ x}) := by
  have h := meas_sSup_family (fun ρ x => P ρ (-x)) (fun ρ ρ' x h1 h2 => hP ρ ρ' (-x) h1 h2)
  have : (fun ρ => sInf {x | P ρ x}) = fun ρ => -sSup {x | P ρ (-x)} := by
    funext ρ; rw [Real.sInf_def]; rfl
  rw [this]; exact h.neg

theorem iInter_Ici (s : ℝ) : ⋂ n : ℕ, Ici (s - 1 / ((n : ℝ) + 1)) = Ici s := by
  ext x
  simp only [mem_iInter, mem_Ici]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have := h n
    linarith
  · intro h n
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith

theorem iInter_Iic (s : ℝ) : ⋂ n : ℕ, Iic (s + 1 / ((n : ℝ) + 1)) = Iic s := by
  ext x
  simp only [mem_iInter, mem_Iic]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have := h n
    linarith
  · intro h n
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith

theorem real_Ici_ge (F : Measure ℝ) [IsFiniteMeasure F] (s ρ : ℝ)
    (h : ∀ n : ℕ, ρ ≤ F.real (Ici (s - 1 / ((n : ℝ) + 1)))) : ρ ≤ F.real (Ici s) := by
  have hanti : Antitone fun n : ℕ => Ici (s - 1 / ((n : ℝ) + 1)) := by
    intro n m hnm
    apply Ici_subset_Ici.mpr
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Ici.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [iInter_Ici] at ht
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top F (Ici s))).comp ht
  exact ge_of_tendsto' ht' fun n => h n

theorem real_Iic_ge (F : Measure ℝ) [IsFiniteMeasure F] (s ρ : ℝ)
    (h : ∀ n : ℕ, ρ ≤ F.real (Iic (s + 1 / ((n : ℝ) + 1)))) : ρ ≤ F.real (Iic s) := by
  have hanti : Antitone fun n : ℕ => Iic (s + 1 / ((n : ℝ) + 1)) := by
    intro n m hnm
    apply Iic_subset_Iic.mpr
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Iic.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [iInter_Iic] at ht
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top F (Iic s))).comp ht
  exact ge_of_tendsto' ht' fun n => h n

/-- `F(Ici x) → 1` as `x → -∞` (for a probability measure). -/
theorem exists_Ici_gt (F : Measure ℝ) [IsProbabilityMeasure F] (ρ : ℝ) (hρ : ρ < 1) :
    ∃ x : ℝ, ρ ≤ F.real (Ici x) := by
  have hmono : Monotone fun n : ℕ => Ici (-(n : ℝ)) := by
    intro n m h; apply Ici_subset_Ici.mpr; have : (n : ℝ) ≤ m := by exact_mod_cast h
    linarith
  have ht := tendsto_measure_iUnion_atTop (μ := F) hmono
  have hU : ⋃ n : ℕ, Ici (-(n : ℝ)) = univ := by
    ext x; simp only [mem_iUnion, mem_Ici, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge (-x); exact ⟨n, by linarith⟩
  rw [hU, measure_univ] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  simp only [ENNReal.toReal_one] at ht'
  obtain ⟨n, hn⟩ := (ht'.eventually (lt_mem_nhds hρ)).exists
  exact ⟨-(n : ℝ), hn.le⟩

theorem exists_Ici_lt (F : Measure ℝ) [IsProbabilityMeasure F] (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ x : ℝ, F.real (Ici x) < ρ := by
  have hanti : Antitone fun n : ℕ => Ici ((n : ℝ)) := by
    intro n m h; apply Ici_subset_Ici.mpr; exact_mod_cast h
  have ht := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Ici.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  have hU : ⋂ n : ℕ, Ici ((n : ℝ)) = ∅ := by
    ext x; simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt x; exact ⟨n, hn⟩
  rw [hU, measure_empty] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  simp only [ENNReal.toReal_zero] at ht'
  obtain ⟨n, hn⟩ := (ht'.eventually (gt_mem_nhds hρ)).exists
  exact ⟨n, hn⟩

theorem exists_Iic_gt (F : Measure ℝ) [IsProbabilityMeasure F] (ρ : ℝ) (hρ : ρ < 1) :
    ∃ x : ℝ, ρ ≤ F.real (Iic x) := by
  have hmono : Monotone fun n : ℕ => Iic ((n : ℝ)) := by
    intro n m h; apply Iic_subset_Iic.mpr; exact_mod_cast h
  have ht := tendsto_measure_iUnion_atTop (μ := F) hmono
  have hU : ⋃ n : ℕ, Iic ((n : ℝ)) = univ := by
    ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge x
  rw [hU, measure_univ] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  simp only [ENNReal.toReal_one] at ht'
  obtain ⟨n, hn⟩ := (ht'.eventually (lt_mem_nhds hρ)).exists
  exact ⟨n, hn.le⟩

theorem exists_Iic_lt (F : Measure ℝ) [IsProbabilityMeasure F] (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ x : ℝ, F.real (Iic x) < ρ := by
  have hanti : Antitone fun n : ℕ => Iic (-(n : ℝ)) := by
    intro n m h; apply Iic_subset_Iic.mpr; have : (n : ℝ) ≤ m := by exact_mod_cast h
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Iic.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  have hU : ⋂ n : ℕ, Iic (-(n : ℝ)) = ∅ := by
    ext x; simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (-x); exact ⟨n, by linarith⟩
  rw [hU, measure_empty] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  simp only [ENNReal.toReal_zero] at ht'
  obtain ⟨n, hn⟩ := (ht'.eventually (gt_mem_nhds hρ)).exists
  exact ⟨-(n : ℝ), hn⟩

/-- Characterization of the buyer quantile. -/
theorem bq_ge_iff (F : Measure ℝ) [IsProbabilityMeasure F] {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (x : ℝ) : x ≤ buyerQuantile F ρ ↔ ρ ≤ F.real (Ici x) := by
  set S := {x : ℝ | ρ ≤ F.real (Ici x)} with hS
  have hne : S.Nonempty := exists_Ici_gt F ρ hρ.2
  have hbdd : BddAbove S := by
    obtain ⟨y, hy⟩ := exists_Ici_lt F ρ hρ.1
    refine ⟨y, fun z hz => ?_⟩
    by_contra hzy; push Not at hzy
    have : F.real (Ici z) ≤ F.real (Ici y) := measureReal_mono (Ici_subset_Ici.mpr hzy.le)
    have hz' : ρ ≤ F.real (Ici z) := hz
    linarith
  unfold buyerQuantile
  rw [← hS]
  constructor
  · intro hx
    have hs : ρ ≤ F.real (Ici (sSup S)) := by
      apply real_Ici_ge
      intro n
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨y, hyS, hy⟩ := exists_lt_of_lt_csSup hne (show sSup S - 1 / ((n : ℝ) + 1) < sSup S by
        linarith)
      exact le_trans (hyS : ρ ≤ F.real (Ici y)) (measureReal_mono (Ici_subset_Ici.mpr hy.le))
    exact le_trans hs (measureReal_mono (Ici_subset_Ici.mpr hx))
  · intro hx; exact le_csSup hbdd hx

/-- Characterization of the seller quantile. -/
theorem sq_le_iff (G : Measure ℝ) [IsProbabilityMeasure G] {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (x : ℝ) : sellerQuantile G σ ≤ x ↔ σ ≤ G.real (Iic x) := by
  set T := {x : ℝ | σ ≤ G.real (Iic x)} with hT
  have hne : T.Nonempty := exists_Iic_gt G σ hσ.2
  have hbdd : BddBelow T := by
    obtain ⟨y, hy⟩ := exists_Iic_lt G σ hσ.1
    refine ⟨y, fun z hz => ?_⟩
    by_contra hzy; push Not at hzy
    have : G.real (Iic z) ≤ G.real (Iic y) := measureReal_mono (Iic_subset_Iic.mpr hzy.le)
    have hz' : σ ≤ G.real (Iic z) := hz
    linarith
  unfold sellerQuantile
  rw [← hT]
  constructor
  · intro hx
    have hs : σ ≤ G.real (Iic (sInf T)) := by
      apply real_Iic_ge
      intro n
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨y, hyT, hy⟩ := exists_lt_of_csInf_lt hne (show sInf T < sInf T + 1 / ((n : ℝ) + 1) by
        linarith)
      exact le_trans (hyT : σ ≤ G.real (Iic y)) (measureReal_mono (Iic_subset_Iic.mpr hy.le))
    exact le_trans hs (measureReal_mono (Iic_subset_Iic.mpr hx))
  · intro hx; exact csInf_le hbdd hx

end MatchingGFT.TightE.Bridge.AuxB

namespace MatchingGFT.TightE.Bridge

open AuxB

variable {F G : Measure ℝ}

theorem measurable_buyerQuantile (F : Measure ℝ) : Measurable (buyerQuantile F) := by
  have := meas_sSup_family (fun ρ x => ρ ≤ F.real (Ici x)) (fun ρ ρ' x h1 h2 => le_trans h1 h2)
  exact this

theorem measurable_sellerQuantile (G : Measure ℝ) : Measurable (sellerQuantile G) := by
  have := meas_sInf_family (fun ρ x => ρ ≤ G.real (Iic x)) (fun ρ ρ' x h1 h2 => le_trans h1 h2)
  exact this

theorem buyerQuantile_anti (F : Measure ℝ) [IsProbabilityMeasure F] :
    AntitoneOn (buyerQuantile F) (Ioo 0 1) := by
  intro ρ hρ ρ' hρ' h
  rw [bq_ge_iff F hρ]
  exact le_trans h ((bq_ge_iff F hρ' _).mp le_rfl)

theorem sellerQuantile_mono (G : Measure ℝ) [IsProbabilityMeasure G] :
    MonotoneOn (sellerQuantile G) (Ioo 0 1) := by
  intro σ hσ σ' hσ' h
  rw [sq_le_iff G hσ]
  exact le_trans h ((sq_le_iff G hσ' _).mp le_rfl)

theorem buyerQuantile_lc (F : Measure ℝ) [IsProbabilityMeasure F] :
    ∀ ρ ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt (buyerQuantile F) (Iio ρ) ρ := by
  intro ρ hρ
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hρ.1] with y hy
    exact lt_of_lt_of_le ha (buyerQuantile_anti F ⟨hy.1, hy.2.trans hρ.2⟩ hρ hy.2.le)
  · have h1 : F.real (Ici b) < ρ := by
      by_contra hc; push Not at hc
      have := (bq_ge_iff F hρ b).mpr hc
      linarith
    have h2 : max (F.real (Ici b)) 0 < ρ := max_lt h1 hρ.1
    filter_upwards [Ioo_mem_nhdsLT h2] with y hy
    have hy0 : 0 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
    have hyb : F.real (Ici b) < y := lt_of_le_of_lt (le_max_left _ _) hy.1
    by_contra hc; push Not at hc
    have := (bq_ge_iff F ⟨hy0, hy.2.trans hρ.2⟩ b).mp hc
    linarith

theorem sellerQuantile_lc (G : Measure ℝ) [IsProbabilityMeasure G] :
    ∀ σ ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt (sellerQuantile G) (Iio σ) σ := by
  intro σ hσ
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have h1 : G.real (Iic a) < σ := by
      by_contra hc; push Not at hc
      have := (sq_le_iff G hσ a).mpr hc
      linarith
    have h2 : max (G.real (Iic a)) 0 < σ := max_lt h1 hσ.1
    filter_upwards [Ioo_mem_nhdsLT h2] with y hy
    have hy0 : 0 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
    have hya : G.real (Iic a) < y := lt_of_le_of_lt (le_max_left _ _) hy.1
    by_contra hc; push Not at hc
    have := (sq_le_iff G ⟨hy0, hy.2.trans hσ.2⟩ a).mp hc
    linarith
  · filter_upwards [Ioo_mem_nhdsLT hσ.1] with y hy
    exact lt_of_le_of_lt (sellerQuantile_mono G ⟨hy.1, hy.2.trans hσ.2⟩ hσ hy.2.le) hb

theorem volume_Ioo_inter_Iic (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    volume (Ioo (0 : ℝ) 1 ∩ Iic c) = ENNReal.ofReal c := by
  rcases eq_or_lt_of_le hc1 with h | h
  · subst h
    rw [Set.inter_eq_left.mpr (fun x hx => (mem_Iic.mpr hx.2.le)), Real.volume_Ioo]; simp
  · have : Ioo (0 : ℝ) 1 ∩ Iic c = Ioc 0 c := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, lt_of_le_of_lt h3 h⟩, h3⟩
    rw [this, Real.volume_Ioc, sub_zero]

theorem map_buyerQuantile (F : Measure ℝ) [IsProbabilityMeasure F] :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (buyerQuantile F) = F := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
    constructor; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [Measure.map_apply (measurable_buyerQuantile F) measurableSet_Ici,
    Measure.restrict_apply (measurable_buyerQuantile F measurableSet_Ici)]
  have : buyerQuantile F ⁻¹' Ici a ∩ Ioo 0 1 = Ioo (0 : ℝ) 1 ∩ Iic (F.real (Ici a)) := by
    ext ρ; simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Iic]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, (bq_ge_iff F h2 a).mp h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨(bq_ge_iff F h1 a).mpr h2, h1⟩
  rw [this, volume_Ioo_inter_Iic _ measureReal_nonneg measureReal_le_one, ofReal_measureReal]

theorem map_sellerQuantile (G : Measure ℝ) [IsProbabilityMeasure G] :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (sellerQuantile G) = G := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
    constructor; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply (measurable_sellerQuantile G) measurableSet_Iic,
    Measure.restrict_apply (measurable_sellerQuantile G measurableSet_Iic)]
  have : sellerQuantile G ⁻¹' Iic a ∩ Ioo 0 1 = Ioo (0 : ℝ) 1 ∩ Iic (G.real (Iic a)) := by
    ext ρ; simp only [mem_inter_iff, mem_preimage, mem_Iic]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, (sq_le_iff G h2 a).mp h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨(sq_le_iff G h1 a).mpr h2, h1⟩
  rw [this, volume_Ioo_inter_Iic _ measureReal_nonneg measureReal_le_one, ofReal_measureReal]

theorem buyerQuantile_nonneg (hF : IsTypeLaw F) : ∀ ρ ∈ Ioo (0 : ℝ) 1, 0 ≤ buyerQuantile F ρ := by
  have := hF.1
  intro ρ hρ
  rw [bq_ge_iff F hρ]
  have h1 : F (Ici 0) = 1 := by
    rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), hF.2.1, measure_univ]
    simp
  have : F.real (Ici 0) = 1 := by simp [Measure.real, h1]
  rw [this]; exact hρ.2.le

theorem sellerQuantile_nonneg (hG : IsTypeLaw G) : ∀ σ ∈ Ioo (0 : ℝ) 1, 0 ≤ sellerQuantile G σ := by
  have := hG.1
  intro σ hσ
  by_contra hc; push Not at hc
  have h := (sq_le_iff G hσ (sellerQuantile G σ)).mp le_rfl
  have h0 : G.real (Iic (sellerQuantile G σ)) = 0 := by
    have : G (Iic (sellerQuantile G σ)) = 0 :=
      measure_mono_null (Iic_subset_Iio.mpr hc) hG.2.1
    simp [Measure.real, this]
  linarith [hσ.1]

theorem integrableOn_buyerQuantile (hF : IsTypeLaw F) : IntegrableOn (buyerQuantile F) (Ioo 0 1) := by
  have := hF.1
  have h := hF.2.2
  rw [← map_buyerQuantile F] at h
  have := (integrable_map_measure (g := fun x : ℝ => x) (f := buyerQuantile F)
    (measurable_id.aestronglyMeasurable) (measurable_buyerQuantile F).aemeasurable).mp h
  exact this

theorem integrableOn_sellerQuantile (hG : IsTypeLaw G) :
    IntegrableOn (sellerQuantile G) (Ioo 0 1) := by
  have := hG.1
  have h := hG.2.2
  rw [← map_sellerQuantile G] at h
  have := (integrable_map_measure (g := fun x : ℝ => x) (f := sellerQuantile G)
    (measurable_id.aestronglyMeasurable) (measurable_sellerQuantile G).aemeasurable).mp h
  exact this

end MatchingGFT.TightE.Bridge

namespace MatchingGFT.TightE.Bridge.AuxB

variable {F G : Measure ℝ}

end MatchingGFT.TightE.Bridge.AuxB

namespace MatchingGFT.TightE.Bridge

open AuxB

variable {F G : Measure ℝ}

end MatchingGFT.TightE.Bridge

namespace MatchingGFT.TightE.Bridge.AuxB

variable {F G : Measure ℝ}

end MatchingGFT.TightE.Bridge.AuxB

namespace MatchingGFT.TightE.Bridge

open AuxB

variable {F G : Measure ℝ}

end MatchingGFT.TightE.Bridge


