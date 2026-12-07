-- Prove2me | solution 1 for ZKSheafPCP.lemma_6_24
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:46:31.787484+00:00
-- url     : https://prove2.me/submissions/4eb3cae0-5930-4948-a838-40d7083017a9

import Mathlib
import Definitions.hex_dc.hex_f2.Def_ZKSheafPCP_LocalCodes

set_option autoImplicit false

open Classical

namespace ZK624
open ZKSheafPCP

variable {F D : Type} [Field F] [Fintype F] [Fintype D]

/-- An MDS code on `σ` has no nonzero word vanishing on `dim C` coordinates of `σ`. -/
lemma mds_inj (σ : Finset D) (C : Submodule F (D → F))
    (hsupp : ∀ c ∈ C, ∀ x, x ∉ σ → c x = 0) (hMDS : IsMDS σ C) (T : Finset D) (hT : T ⊆ σ)
    (hk : T.card = Module.finrank F C) : ∀ c ∈ C, (∀ x ∈ T, c x = 0) → c = 0 := by
  intro c hc h0
  by_contra hne
  have h := hMDS c hc hne
  have hsub : (σ.filter fun x => c x ≠ 0) ⊆ σ \ T := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_sdiff]
    exact ⟨hx.1, fun hxT => hx.2 (h0 x hxT)⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hT] at h2
  have h3 := Finset.card_le_card hT
  omega

lemma finrank_le (σ : Finset D) (C : Submodule F (D → F))
    (hsupp : ∀ c ∈ C, ∀ x, x ∉ σ → c x = 0) : Module.finrank F C ≤ σ.card := by
  let r : C →ₗ[F] (↥σ → F) :=
    { toFun := fun c x => (c : D → F) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hr : Function.Injective r := by
    intro c c' h
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ σ
    · exact congrFun h ⟨x, hx⟩
    · rw [hsupp _ c.2 x hx, hsupp _ c'.2 x hx]
  have := LinearMap.finrank_le_finrank_of_injective hr
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this

/-- Any `≤ dim C` coordinates of an MDS code on `σ` can be prescribed. -/
lemma mds_surj (σ : Finset D) (C : Submodule F (D → F))
    (hsupp : ∀ c ∈ C, ∀ x, x ∉ σ → c x = 0) (hMDS : IsMDS σ C) (T : Finset D) (hT : T ⊆ σ)
    (hk : T.card ≤ Module.finrank F C) (v : D → F) : ∃ c ∈ C, ∀ x ∈ T, c x = v x := by
  obtain ⟨T', hTT', hT'σ, hT'c⟩ :=
    Finset.exists_subsuperset_card_eq hT hk (finrank_le σ C hsupp)
  let r : C →ₗ[F] (↥T' → F) :=
    { toFun := fun c x => (c : D → F) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hr : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    apply Subtype.ext
    refine mds_inj σ C hsupp hMDS T' hT'σ hT'c c c.2 fun x hx => ?_
    exact congrFun hc ⟨x, hx⟩
  have hdim : Module.finrank F C = Module.finrank F (↥T' → F) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hT'c]
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hr
    (fun x => v x)
  refine ⟨c, c.2, fun x hx => ?_⟩
  exact congrFun hc ⟨x, hTT' hx⟩

theorem main (PP : CodedSpace D) (𝓕 : LocalCodes F D)
    (h𝓕 : 𝓕.IsSheaf PP) (σ : Finset D) (hσ : σ ∈ PP.P) (hMDS : IsMDS σ (𝓕.code σ))
    (U : Finset (Finset D)) :
    ((σ ∩ supp U).card ≤ Module.finrank F (𝓕.code σ) → 𝓕.Extendable U (U ∪ PP.geq σ)) ∧
    ((σ ∩ supp U).card = Module.finrank F (𝓕.code σ) →
      𝓕.UniquelyExtendable U (U ∪ PP.geq σ)) := by
  have hsupp := h𝓕.1 σ hσ
  have hgeq : ∀ τ ∈ PP.geq σ, τ ∈ PP.P ∧ τ ⊆ σ := fun τ hτ => by
    simpa [CodedSpace.geq] using hτ
  have hσgeq : σ ∈ PP.geq σ := by simp [CodedSpace.geq, hσ]
  have hsuppV : ∀ x, x ∈ supp (U ∪ PP.geq σ) → x ∈ supp U ∨ x ∈ σ := by
    intro x hx
    simp only [supp, Finset.mem_biUnion, Finset.mem_union, id] at hx
    obtain ⟨τ, hτ | hτ, hxτ⟩ := hx
    · left; simp only [supp, Finset.mem_biUnion, id]; exact ⟨τ, hτ, hxτ⟩
    · right; exact (hgeq τ hτ).2 hxτ
  have hmemU : ∀ τ ∈ U, ∀ x ∈ τ, x ∈ supp U := by
    intro τ hτ x hx; simp only [supp, Finset.mem_biUnion, id]; exact ⟨τ, hτ, hx⟩
  have hσV : ∀ x ∈ σ, x ∈ supp (U ∪ PP.geq σ) := by
    intro x hx; simp only [supp, Finset.mem_biUnion, id, Finset.mem_union]
    exact ⟨σ, Or.inr hσgeq, hx⟩
  have hUV : ∀ x ∈ supp U, x ∈ supp (U ∪ PP.geq σ) := by
    intro x hx; simp only [supp, Finset.mem_biUnion, id, Finset.mem_union] at hx ⊢
    obtain ⟨τ, hτ, hxτ⟩ := hx; exact ⟨τ, Or.inl hτ, hxτ⟩
  -- existence
  have hex : (σ ∩ supp U).card ≤ Module.finrank F (𝓕.code σ) →
      𝓕.Extendable U (U ∪ PP.geq σ) := by
    intro hk f hf
    obtain ⟨c, hc, hcf⟩ := mds_surj σ (𝓕.code σ) hsupp hMDS (σ ∩ supp U)
      Finset.inter_subset_left hk f
    let g : D → F := fun x => if x ∈ supp U then f x else c x
    have hgσ : restr σ g = c := by
      funext x
      simp only [restr, g]
      by_cases hx : x ∈ σ
      · rw [if_pos hx]
        by_cases hxU : x ∈ supp U
        · rw [if_pos hxU, hcf x (Finset.mem_inter.2 ⟨hx, hxU⟩)]
        · rw [if_neg hxU]
      · rw [if_neg hx, hsupp c hc x hx]
    refine ⟨g, ⟨fun x hx => ?_, fun τ hτ => ?_⟩, ?_⟩
    · simp only [g]
      have hxU : x ∉ supp U := fun h => hx (hUV x h)
      have hxσ : x ∉ σ := fun h => hx (hσV x h)
      rw [if_neg hxU, hsupp c hc x hxσ]
    · rcases Finset.mem_union.1 hτ with hτ | hτ
      · have : restr τ g = restr τ f := by
          funext x; simp only [restr, g]
          split_ifs with h1 h2 <;> first | rfl | exact absurd (hmemU τ hτ x h1) h2
        rw [this]; exact hf.2 τ hτ
      · obtain ⟨hτP, hτσ⟩ := hgeq τ hτ
        have : restr τ g = restr τ c := by
          funext x; simp only [restr]
          split_ifs with h1
          · rw [← hgσ]; simp [restr, hτσ h1]
          · rfl
        rw [this]; exact h𝓕.2 σ hσ τ hτP hτσ c hc
    · funext x; simp only [restr, g]
      split_ifs with h1
      · rfl
      · exact (hf.1 x h1).symm
  refine ⟨hex, fun hk f hf => ?_⟩
  obtain ⟨g, hg, hgf⟩ := hex hk.le f hf
  refine ⟨g, ⟨hg, hgf⟩, fun g' ⟨hg', hg'f⟩ => ?_⟩
  -- g' - g vanishes everywhere
  have hσ1 := hg.2 σ (Finset.mem_union.2 (Or.inr hσgeq))
  have hσ2 := hg'.2 σ (Finset.mem_union.2 (Or.inr hσgeq))
  have hdiff : restr σ g' - restr σ g = 0 := by
    refine mds_inj σ (𝓕.code σ) hsupp hMDS (σ ∩ supp U) Finset.inter_subset_left hk _
      (Submodule.sub_mem _ hσ2 hσ1) fun x hx => ?_
    obtain ⟨hxσ, hxU⟩ := Finset.mem_inter.1 hx
    have e1 := congrFun hgf x
    have e2 := congrFun hg'f x
    simp only [restr, if_pos hxU] at e1 e2
    simp [restr, if_pos hxσ, e1, e2]
  funext x
  by_cases hxU : x ∈ supp U
  · have e1 := congrFun hgf x
    have e2 := congrFun hg'f x
    simp only [restr, if_pos hxU] at e1 e2
    rw [e1, e2]
  · by_cases hxσ : x ∈ σ
    · have := congrFun hdiff x
      simp only [restr, if_pos hxσ, Pi.sub_apply, Pi.zero_apply] at this
      exact sub_eq_zero.1 this
    · have hxV : x ∉ supp (U ∪ PP.geq σ) := fun h => (hsuppV x h).elim hxU hxσ
      rw [hg.1 x hxV, hg'.1 x hxV]

end ZK624

open ZKSheafPCP in
theorem solution {F D : Type} [Field F] [Fintype F] [Fintype D] (PP : CodedSpace D) (𝓕 : LocalCodes F D)
    (h𝓕 : 𝓕.IsSheaf PP) (σ : Finset D) (hσ : σ ∈ PP.P) (hMDS : IsMDS σ (𝓕.code σ))
    (U : Finset (Finset D)) (hU : PP.IsUpper U) :
    ((σ ∩ supp U).card ≤ Module.finrank F (𝓕.code σ) → 𝓕.Extendable U (U ∪ PP.geq σ)) ∧
    ((σ ∩ supp U).card = Module.finrank F (𝓕.code σ) → 𝓕.UniquelyExtendable U (U ∪ PP.geq σ)) :=
  ZK624.main PP 𝓕 h𝓕 σ hσ hMDS U
