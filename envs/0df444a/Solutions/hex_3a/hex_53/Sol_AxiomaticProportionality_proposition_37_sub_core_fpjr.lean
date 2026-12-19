-- Prove2me | solution 1 for AxiomaticProportionality.proposition_37_sub_core_fpjr
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:42:18.84579+00:00
-- url     : https://prove2.me/submissions/7b02415e-f69e-4b4a-8f53-01aabf03e544

import Mathlib
import Definitions.hex_ca.hex_19.Def_AxiomaticProportionality_FullNotions

open AxiomaticProportionality

theorem solution : Refines SubCore FPJR := by
  intro I W hW
  change W ∈ {W | I.IsCommittee W ∧ I.SubCoreCond W} at hW
  change W ∈ {W | I.IsCommittee W ∧ I.FPJRCond W}
  obtain ⟨hcom, hsc⟩ := hW
  refine ⟨hcom, ?_⟩
  intro β h1 h2 T N' hne hcoh
  by_contra hlt
  push Not at hlt
  obtain ⟨hTC, hTA, hTL⟩ := hcoh
  set G := I.groupWinners W N' with hGdef
  have hGW : G ⊆ W := by
    intro x hx
    obtain ⟨i, _, hx⟩ := Finset.mem_biUnion.1 hx
    exact (Finset.mem_inter.1 hx).2
  have hAG : ∀ i ∈ N', I.A i ∩ W ⊆ G := fun i hi x hx => Finset.mem_biUnion.2 ⟨i, hi, hx⟩
  set D := T \ W with hD
  set r := (G \ T).card with hr
  have hGsplit : G.card = (G ∩ T).card + (G \ T).card := by
    rw [add_comm]; exact (Finset.card_sdiff_add_card_inter G T).symm
  -- each voter has at least r+1 elements of D
  have hAD : ∀ i ∈ N', r + 1 ≤ (I.A i ∩ D).card := by
    intro i hi
    have hsub : I.A i ∩ T ⊆ (G ∩ T) ∪ (I.A i ∩ D) := by
      intro x hx
      rw [Finset.mem_inter] at hx
      by_cases hxW : x ∈ W
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hAG i hi (Finset.mem_inter.2 ⟨hx.1, hxW⟩), hx.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hx.1, Finset.mem_sdiff.2 ⟨hx.2, hxW⟩⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have := hTA i hi
    omega
  obtain ⟨i0, hi0⟩ := hne
  have hDr : r ≤ D.card := by
    have := hAD i0 hi0
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := I.A i0) (s₂ := D))
    omega
  obtain ⟨X, hXD, hXcard⟩ := Finset.exists_subset_card_eq (s := D) (n := D.card - r) (by omega)
  have hAX : ∀ i ∈ N', (I.A i ∩ X).Nonempty := by
    intro i hi
    rw [← Finset.card_pos]
    have hsub : I.A i ∩ D ⊆ (I.A i ∩ X) ∪ (D \ X) := by
      intro x hx
      rw [Finset.mem_inter] at hx
      by_cases hxX : x ∈ X
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hx.1, hxX⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx.2, hxX⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (D \ X).card = D.card - X.card := Finset.card_sdiff_of_subset hXD
    have := hAD i hi
    omega
  -- |G ∩ T| + |D| ≤ |T|
  have hGTD : (G ∩ T).card + D.card ≤ T.card := by
    have hdisj : Disjoint (G ∩ T) D := by
      rw [Finset.disjoint_left]
      intro x hx hxD
      exact (Finset.mem_sdiff.1 hxD).2 (hGW (Finset.mem_inter.1 hx).1)
    rw [← Finset.card_union_of_disjoint hdisj]
    apply Finset.card_le_card
    apply Finset.union_subset Finset.inter_subset_right Finset.sdiff_subset
  have hNn : N'.card ≤ I.n := by
    calc N'.card ≤ (Finset.univ : Finset (Fin I.n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = I.n := by simp
  have hT1 : 1 ≤ T.card := by
    have := hTA i0 hi0
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := I.A i0) (s₂ := T))
    omega
  apply hsc
  refine ⟨T.card, hT1, ?_, N', G ∪ X, ?_, hTL, ?_, ?_⟩
  · by_contra hk
    push Not at hk
    have : I.k * N'.card ≤ I.k * I.n := Nat.mul_le_mul_left _ hNn
    have : I.k * I.n < T.card * I.n := Nat.mul_lt_mul_of_pos_right hk I.n_pos
    omega
  · exact Finset.union_subset (hGW.trans hcom.1) (hXD.trans (Finset.sdiff_subset.trans hTC))
  · have := Finset.card_union_le G X
    omega
  · intro i hi
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro x hx
      exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).1, Finset.mem_union_left _ (hAG i hi hx)⟩
    · intro heq
      obtain ⟨y, hy⟩ := hAX i hi
      rw [Finset.mem_inter] at hy
      have hyC : y ∈ I.A i ∩ (G ∪ X) := Finset.mem_inter.2 ⟨hy.1, Finset.mem_union_right _ hy.2⟩
      rw [← heq] at hyC
      exact (Finset.mem_sdiff.1 (hXD hy.2)).2 (Finset.mem_inter.1 hyC).2
