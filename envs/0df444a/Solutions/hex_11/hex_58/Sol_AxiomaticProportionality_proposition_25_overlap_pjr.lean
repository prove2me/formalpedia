-- Prove2me | solution 1 for AxiomaticProportionality.proposition_25_overlap_pjr
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:40:42.945654+00:00
-- url     : https://prove2.me/submissions/a69e4ae0-0778-43c5-bf91-25433c824ce4

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_d3.hex_a5.Def_AxiomaticProportionality_VariantNotions

open AxiomaticProportionality

theorem P4AP25_nonempty (I : Instance) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (N' : Finset (Fin I.n))
    (hL : I.IsLarge ℓ N') : N'.Nonempty := by
  rcases N'.eq_empty_or_nonempty with h | h
  · subst h
    unfold Instance.IsLarge at hL
    rw [Finset.card_empty, mul_zero] at hL
    have := Nat.mul_le_mul h1 I.n_pos
    omega
  · exact h

theorem P4AP25_wf : IsWitnessFunction OverlapPJR wOverlapPJR := by
  refine ⟨?_, ?_, ?_⟩
  · intro I W _ h
    obtain ⟨ℓ, h1, -, -, hL, -⟩ := h
    have := P4AP25_nonempty I ℓ h1 ∅ hL
    simp at this
  · intro I W hW
    constructor
    · intro hW'
      change W ∈ {W | I.IsCommittee W ∧ I.OverlapPJRCond W} at hW'
      ext N'
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨ℓ, h1, h2, hcoh, hL, heq, hlt⟩
      exact hW'.2 ⟨ℓ, h1, h2, N', hcoh, hL, heq, hlt⟩
    · intro he
      change W ∈ {W | I.IsCommittee W ∧ I.OverlapPJRCond W}
      refine ⟨hW, ?_⟩
      rintro ⟨ℓ, h1, h2, N', hcoh, hL, heq, hlt⟩
      have : N' ∈ wOverlapPJR I W := ⟨ℓ, h1, h2, hcoh, hL, heq, hlt⟩
      rw [he] at this
      exact this
  · intro I I₂ W W₂ N' N₂ hn hN' hemb
    obtain ⟨ℓ, h1, h2, hcoh, hL, heq, hlt⟩ := hN'
    obtain ⟨hk, hW, hW₂, φN, φC, hbij, hinj, hmaps, himg, hiff⟩ := hemb
    obtain ⟨j0, hj0⟩ := P4AP25_nonempty I ℓ h1 N' hL
    have hWrel : ∀ w ∈ W, w ∈ I.relevant W N' := fun w hw => Finset.mem_union_left _ hw
    have hcard : N'.card = N₂.card :=
      Finset.card_nbij φN (fun a ha => hbij.mapsTo ha) hbij.injOn hbij.surjOn
    -- A₂ (φN j) ∩ W₂ = image of A j ∩ W
    have himgW : ∀ j ∈ N', I₂.A (φN j) ∩ W₂ = (I.A j ∩ W).image φC := by
      intro j hj
      ext x
      constructor
      · intro hx
        rw [Finset.mem_inter] at hx
        rw [← himg] at hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx.2
        exact Finset.mem_image.2 ⟨w, Finset.mem_inter.2 ⟨(hiff j hj w (hWrel w hw)).2 hx.1, hw⟩, rfl⟩
      · intro hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
        rw [Finset.mem_inter] at hw
        refine Finset.mem_inter.2 ⟨(hiff j hj w (hWrel w hw.2)).1 hw.1, ?_⟩
        rw [← himg]
        exact Finset.mem_image_of_mem _ hw.2
    have hcardW : ∀ j ∈ N', (I₂.A (φN j) ∩ W₂).card = (I.A j ∩ W).card := by
      intro j hj
      rw [himgW j hj]
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      exact hinj (hWrel a (Finset.mem_inter.1 ha).2) (hWrel b (Finset.mem_inter.1 hb).2) hab
    refine ⟨ℓ, h1, hk ▸ h2, ?_, ?_, ?_, ?_⟩
    · -- cohesive
      unfold Instance.IsCohesive at hcoh ⊢
      have hsub : (I.commonApprovals N').image φC ⊆ I₂.commonApprovals N₂ := by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
        have hcA : ∀ j ∈ N', c ∈ I.A j := (Finset.mem_filter.1 hc).2
        have hcrel : c ∈ I.relevant W N' :=
          Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j0, hj0, hcA j0 hj0⟩)
        refine Finset.mem_filter.2 ⟨I₂.A_subset _ ((hiff j0 hj0 c hcrel).1 (hcA j0 hj0)), ?_⟩
        intro j₂ hj₂
        obtain ⟨j, hj, rfl⟩ := hbij.surjOn hj₂
        exact (hiff j hj c hcrel).1 (hcA j hj)
      have hinj' : Set.InjOn φC (I.commonApprovals N' : Set ℕ) := by
        intro a ha b hb hab
        have haA : ∀ j ∈ N', a ∈ I.A j := (Finset.mem_filter.1 ha).2
        have hbA : ∀ j ∈ N', b ∈ I.A j := (Finset.mem_filter.1 hb).2
        exact hinj (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j0, hj0, haA j0 hj0⟩))
          (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j0, hj0, hbA j0 hj0⟩)) hab
      calc ℓ ≤ (I.commonApprovals N').card := hcoh
        _ = ((I.commonApprovals N').image φC).card := (Finset.card_image_of_injOn hinj').symm
        _ ≤ _ := Finset.card_le_card hsub
    · unfold Instance.IsLarge at hL ⊢
      have e : ℓ * I₂.n = ℓ * I.n := congrArg (ℓ * ·) hn
      rw [e, hk, ← hcard]
      exact hL
    · intro i₂ hi₂ j₂ hj₂
      obtain ⟨i, hi, rfl⟩ := hbij.surjOn hi₂
      obtain ⟨j, hj, rfl⟩ := hbij.surjOn hj₂
      rw [himgW i hi, himgW j hj, heq i hi j hj]
    · intro i₂ hi₂
      obtain ⟨i, hi, rfl⟩ := hbij.surjOn hi₂
      rw [hcardW i hi]
      exact hlt i hi

theorem P4AP25_gw (I : Instance) (A' : Fin I.n → Finset ℕ) (h : ∀ i, A' i ⊆ I.C)
    (N' : Finset (Fin I.n)) :
    (I.withProfile A' h).commonApprovals N' = I.C.filter (fun c => ∀ i ∈ N', c ∈ A' i) := rfl

theorem P4AP25_lq : LowerQuotaExtension OverlapPJR := by
  intro I hI
  obtain ⟨P, hPne, hPdisj, hPC, hAP⟩ := hI
  ext W
  constructor
  · intro hW
    change W ∈ {W | I.IsCommittee W ∧ I.OverlapPJRCond W} at hW
    refine ⟨hW.1, ?_⟩
    intro i
    by_contra hcon
    push Not at hcon
    set N' := I.partyVoters i with hN'
    have hiN : i ∈ N' := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    have hAN : ∀ j ∈ N', I.A j = I.A i := fun j hj => (Finset.mem_filter.1 hj).2
    have hlt1 := lt_of_lt_of_le hcon (min_le_left _ _)
    have hlt2 := lt_of_lt_of_le hcon (min_le_right _ _)
    have hlarge : ((W ∩ I.A i).card + 1) * I.n ≤ I.k * N'.card :=
      (Nat.le_div_iff_mul_le I.n_pos).1 hlt1
    have hNn : N'.card ≤ I.n := by
      calc N'.card ≤ (Finset.univ : Finset (Fin I.n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = I.n := by simp
    apply hW.2
    refine ⟨(W ∩ I.A i).card + 1, by omega, ?_, N', ?_, hlarge, ?_, ?_⟩
    · by_contra hk
      push Not at hk
      have : I.k * N'.card ≤ I.k * I.n := Nat.mul_le_mul_left _ hNn
      have : I.k * I.n < ((W ∩ I.A i).card + 1) * I.n := Nat.mul_lt_mul_of_pos_right hk I.n_pos
      omega
    · unfold Instance.IsCohesive
      have hsub : I.A i ⊆ I.commonApprovals N' := by
        intro c hc
        refine Finset.mem_filter.2 ⟨I.A_subset i hc, fun j hj => ?_⟩
        rw [hAN j hj]
        exact hc
      exact le_trans hlt2 (Finset.card_le_card hsub)
    · intro a ha b hb
      rw [hAN a ha, hAN b hb]
    · intro j hj
      rw [hAN j hj, Finset.inter_comm]
      omega
  · intro hW
    obtain ⟨hcom, hLQ⟩ := hW
    refine ⟨hcom, ?_⟩
    rintro ⟨ℓ, h1, h2, N', hcoh, hL, heq, hlt⟩
    obtain ⟨i, hi⟩ := P4AP25_nonempty I ℓ h1 N' hL
    unfold Instance.IsCohesive at hcoh
    obtain ⟨c, hc⟩ : (I.commonApprovals N').Nonempty := by
      rw [← Finset.card_pos]; omega
    have hcA : ∀ j ∈ N', c ∈ I.A j := (Finset.mem_filter.1 hc).2
    have hsame : ∀ j ∈ N', I.A j = I.A i := by
      intro j hj
      by_contra hne
      have := hPdisj (hAP j) (hAP i) hne
      exact Finset.disjoint_left.1 this (hcA j hj) (hcA i hi)
    have hNsub : N' ⊆ I.partyVoters i := fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, hsame j hj⟩
    have hcaSub : I.commonApprovals N' ⊆ I.A i := fun x hx => (Finset.mem_filter.1 hx).2 i hi
    have hℓA : ℓ ≤ (I.A i).card := le_trans hcoh (Finset.card_le_card hcaSub)
    have hℓq : ℓ ≤ I.k * (I.partyVoters i).card / I.n := by
      rw [Nat.le_div_iff_mul_le I.n_pos]
      exact le_trans hL (Nat.mul_le_mul_left _ (Finset.card_le_card hNsub))
    have := hLQ i
    have := hlt i hi
    rw [Finset.inter_comm] at this
    have : ℓ ≤ min (I.k * (I.partyVoters i).card / I.n) (I.A i).card := le_min hℓq hℓA
    omega

theorem solution :
    LowerQuotaExtension OverlapPJR ∧ CohesivenessBased OverlapPJR wOverlapPJR ∧
      MergeProofness OverlapPJR wOverlapPJR := by
  refine ⟨P4AP25_lq, ⟨P4AP25_wf, ?_⟩, ⟨P4AP25_wf, ?_⟩⟩
  · intro I W _ _ N' hN'
    obtain ⟨ℓ, h1, h2, hcoh, hL, heq, hlt⟩ := hN'
    obtain ⟨i, hi⟩ := P4AP25_nonempty I ℓ h1 N' hL
    unfold Instance.IsCohesive at hcoh
    -- some common candidate is outside W
    by_contra hcon
    push Not at hcon
    have hsub : I.commonApprovals N' ⊆ I.A i ∩ W := by
      intro x hx
      have hxA : ∀ j ∈ N', x ∈ I.A j := (Finset.mem_filter.1 hx).2
      refine Finset.mem_inter.2 ⟨hxA i hi, ?_⟩
      by_contra hxW
      obtain ⟨j, hj, hxj⟩ := hcon x
      exact hxj (Finset.mem_sdiff.2 ⟨hxA j hj, hxW⟩)
    have := Finset.card_le_card hsub
    have := hlt i hi
    omega
  · intro I W _ N' hN' A' hA' hout hin
    obtain ⟨ℓ, h1, h2, hcoh, hL, heq, hlt⟩ := hN'
    have hinterW : ∀ i ∈ N', A' i ∩ W = I.A i ∩ W := by
      intro i hi
      apply Finset.Subset.antisymm
      · intro x hx
        rw [Finset.mem_inter] at hx
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 ((hin i hi).2 hx.1)
        rw [heq i hi j hj]
        exact Finset.mem_inter.2 ⟨hxj, hx.2⟩
      · exact Finset.inter_subset_inter_right (hin i hi).1
    refine ⟨ℓ, h1, h2, ?_, hL, ?_, ?_⟩
    · unfold Instance.IsCohesive at hcoh ⊢
      rw [P4AP25_gw]
      refine le_trans hcoh (Finset.card_le_card ?_)
      intro x hx
      refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, fun i hi => ?_⟩
      exact (hin i hi).1 ((Finset.mem_filter.1 hx).2 i hi)
    · intro i hi j hj
      show A' i ∩ W = A' j ∩ W
      rw [hinterW i hi, hinterW j hj, heq i hi j hj]
    · intro i hi
      show (A' i ∩ W).card < ℓ
      rw [hinterW i hi]
      exact hlt i hi
