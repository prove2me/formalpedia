-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:38:36.053865+00:00
-- url     : https://prove2.me/submissions/f2eded44-dae0-426b-92ee-8130f8d41fdc

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

open ExPostPrivacy
open TopologicalSpace Filter

private theorem right_samples (ι : Type) [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] :
    ∃ D : Set ι, D.Countable ∧ ∀ (t : ι) (S : Set ι), S ∈ nhdsWithin t (Set.Ici t) →
      ∃ u ∈ D, u ∈ S := by
  obtain ⟨E,he,hd⟩ := exists_countable_dense ι
  let M := ⋃ B ∈ countableBasis ι, {t : ι | IsGreatest B t}
  have hm : M.Countable := by
    refine (countable_countableBasis ι).biUnion ?_
    intro B _
    apply Set.Subsingleton.countable
    intro x hx y hy
    exact le_antisymm (hy.2 hx.1) (hx.2 hy.1)
  refine ⟨E ∪ M, he.union hm, ?_⟩
  intro t S hS
  obtain ⟨U,hU,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hS
  obtain ⟨B,hB,ht,hB'⟩ := (isBasis_countableBasis ι).mem_nhds_iff.mp hU
  by_cases hx : (B ∩ Set.Ioi t).Nonempty
  · obtain ⟨u,hu,hu'⟩ := hd.exists_mem_open
      ((isOpen_of_mem_countableBasis hB).inter isOpen_Ioi) hx
    exact ⟨u,Or.inl hu,h ⟨hB' hu'.1,le_of_lt hu'.2⟩⟩
  · refine ⟨t,Or.inr (Set.mem_iUnion₂.mpr ⟨B,hB,ht,?_⟩),h ⟨hB' ht,Set.mem_Ici.mpr le_rfl⟩⟩
    intro u hu
    exact le_of_not_gt (fun htu => hx ⟨u,hu,htu⟩)

private theorem finite_ville {Ω ι : Type} [m : MeasurableSpace Ω] [LinearOrder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ι m) (X : ι → Ω → ℝ)
    (hs : Supermartingale X F μ) (hn : ∀ t, ∀ᵐ w ∂μ, 0 ≤ X t w)
    (c : ℝ) (hc : 0 < c) (s : Finset ι) :
    ∀ t : ι, (∀ i ∈ s, t ≤ i) → ∀ A : Set Ω, MeasurableSet[F t] A →
      μ.real (A ∩ {w | ∃ i ∈ s, c ≤ X i w}) * c ≤ ∫ w in A, X t w ∂μ := by
  classical
  induction s using Finset.induction_on_min with
  | empty =>
    intro t _ A _
    simpa using (integral_nonneg_of_ae (ae_restrict_of_ae (s := A) (hn t)))
  | insert a s ha ih =>
    intro t ht A hA
    have hta : t ≤ a := ht a (mem_insert_self _ _)
    have hA' : MeasurableSet[F a] A := F.mono hta _ hA
    let H := {w | c ≤ X a w}
    have hH : MeasurableSet[F a] H :=
      measurableSet_le measurable_const (hs.stronglyAdapted a).measurable
    have h1 : μ.real (A ∩ H) * c ≤ ∫ w in A ∩ H, X a w ∂μ := by
      rw [← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrable_const c).integrableOn (hs.integrable a).integrableOn
        (F.le a _ (hA'.inter hH)) (fun w hw => hw.2)
    have h2 := ih a (fun i hi => (ha i hi).le) (A \ H) (hA'.diff hH)
    have h3 : A ∩ {w | ∃ i ∈ insert a s, c ≤ X i w} ⊆
        (A ∩ H) ∪ ((A \ H) ∩ {w | ∃ i ∈ s, c ≤ X i w}) := by
      rintro w ⟨hw,i,hi,hi'⟩
      by_cases h : w ∈ H
      · exact Or.inl ⟨hw,h⟩
      · exact Or.inr ⟨⟨hw,h⟩,i,(mem_insert.mp hi).resolve_left (by rintro rfl; exact h hi'),hi'⟩
    refine le_trans ?_ (hs.setIntegral_le hta hA)
    rw [← integral_inter_add_sdiff (F.le a _ hH) (hs.integrable a).integrableOn]
    refine le_trans ?_ (add_le_add h1 h2)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      ((measureReal_mono h3).trans (measureReal_union_le _ _)) hc.le


theorem solution {Ω ι : Type} [m : MeasurableSpace Ω]
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ι m) (X : ι → Ω → ℝ) (hs : Supermartingale X F μ)
    (hn : ∀ t, ∀ᵐ w ∂μ, 0 ≤ X t w)
    (hr : ∀ᵐ w ∂μ, ∀ t, ContinuousWithinAt (fun u => X u w) (Set.Ici t) t)
    (hp : 0 < ∫ w, X ⊥ w ∂μ) (β : ℝ) (hb : 0 < β) (hb' : β < 1) :
    μ {w | ∃ t, (∫ v, X ⊥ v ∂μ) / β ≤ X t w} ≤ ENNReal.ofReal β := by
  classical
  obtain ⟨D,hd,hright⟩ := right_samples ι
  have : Countable D := hd.to_subtype
  let a := ∫ w, X ⊥ w ∂μ
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  let c := a/(β + δ)
  have hc : 0 < c := div_pos hp (by positivity)
  have hc' : c < a/β := div_lt_div_of_pos_left hp hb (lt_add_of_pos_right _ hδ)
  let E := fun s : Finset D => {w | ∃ t ∈ s.image Subtype.val, c ≤ X t w}
  have he : Monotone E := by
    intro s t hst w h
    obtain ⟨u,hu,hu'⟩ := h
    exact ⟨u,Finset.image_mono Subtype.val hst hu,hu'⟩
  refine le_trans (b := μ (⋃ s, E s)) (measure_mono_ae ?_) ?_
  · filter_upwards [hr] with w hw h
    obtain ⟨t,ht⟩ := h
    obtain ⟨u,hu,hu'⟩ := hright t {v | c < X v w}
      ((hw t).eventually (lt_mem_nhds (hc'.trans_le ht)))
    exact Set.mem_iUnion.mpr ⟨{⟨u,hu⟩},u,by simp,le_of_lt hu'⟩
  · rw [he.measure_iUnion]
    apply iSup_le
    intro s
    have hm : μ.real (E s) * c ≤ a := by
      simpa [E,a] using finite_ville μ F X hs hn c hc (s.image Subtype.val) ⊥
        (fun _ _ => bot_le) Set.univ MeasurableSet.univ
    have h : μ.real (E s) ≤ β + δ := by
      apply le_of_mul_le_mul_right _ hc
      simpa [c, mul_div_cancel₀ _ (show β + (δ:ℝ) ≠ 0 by positivity)] using hm
    rw [← ofReal_measureReal (μ := μ) (s := E s), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add hb.le δ.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h
