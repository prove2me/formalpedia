-- Prove2me | solution 1 for BeyondGomoryHu.Units.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:49:39.321083+00:00
-- url     : https://prove2.me/submissions/99be51da-8b21-46f4-8c19-0aae4de2a38b

import Mathlib
import Definitions.hex_f3.hex_f3.Def_BeyondGomoryHu_Units_Hierarchy

set_option autoImplicit false

open BeyondGomoryHu.Units

section CutBasics
variable {V : Type} [Fintype V] [DecidableEq V]

theorem bgh_cap_eq_sum (G : WGraph V) (A : Finset V) :
    cap G A = ∑ a, ∑ b, if a ∈ A ∧ b ∉ A then G.w a b else 0 := by
  unfold cap
  have h1 : ∀ a ∈ A, ∑ b ∈ Aᶜ, G.w a b = ∑ b, if a ∈ A ∧ b ∉ A then G.w a b else 0 := by
    intro a ha
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
    · intro b hb
      simp at hb
      simp [hb]
    · intro b hb
      simp [ha, Finset.mem_compl.mp hb]
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro a _ ha
  simp [ha]

theorem bgh_cap_submod (G : WGraph V) (A B : Finset V) :
    cap G (A ∩ B) + cap G (A ∪ B) ≤ cap G A + cap G B := by
  simp only [bgh_cap_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro a _
  apply Finset.sum_le_sum; intro b _
  simp only [Finset.mem_inter, Finset.mem_union]
  by_cases h1 : a ∈ A <;> by_cases h2 : a ∈ B <;> by_cases h3 : b ∈ A <;>
    by_cases h4 : b ∈ B <;> simp [h1, h2, h3, h4]

theorem bgh_cap_compl (G : WGraph V) (A : Finset V) : cap G Aᶜ = cap G A := by
  simp only [bgh_cap_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [G.symm b a]
  simp only [Finset.mem_compl, not_not]
  by_cases h1 : a ∈ A <;> by_cases h2 : b ∈ A <;> simp [h1, h2]

theorem bgh_isCut_of {S A : Finset V} {p q : V} (hp : p ∈ S) (hpA : p ∈ A) (hq : q ∈ S)
    (hqA : q ∉ A) : IsCut S A :=
  ⟨⟨p, by simp [hp, hpA]⟩, ⟨q, by simp [hq, hqA]⟩⟩

theorem bgh_isCut_compl {S A : Finset V} (h : IsCut S A) : IsCut S Aᶜ := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := h
  simp only [Finset.mem_inter, Finset.mem_sdiff] at hp hq
  exact bgh_isCut_of hq.1 (by simp [hq.2]) hp.2 (by simp [hp.1])

theorem bgh_isMincut_compl {G : WGraph V} {S A : Finset V} (h : IsMincut G S A) :
    IsMincut G S Aᶜ :=
  ⟨bgh_isCut_compl h.1, fun B hB => by rw [bgh_cap_compl]; exact h.2 B hB⟩

theorem bgh_uncross {G : WGraph V} {S A B : Finset V} (hA : IsMincut G S A)
    (hB : IsMincut G S B) (h1 : IsCut S (A ∩ B)) (h2 : IsCut S (A ∪ B)) :
    IsMincut G S (A ∩ B) ∧ IsMincut G S (A ∪ B) := by
  have := bgh_cap_submod G A B
  have a1 := hA.2 _ h1
  have a2 := hA.2 _ h2
  have b1 := hB.2 _ h1
  have b2 := hB.2 _ h2
  refine ⟨⟨h1, fun C hC => ?_⟩, ⟨h2, fun C hC => ?_⟩⟩
  · have := hA.2 C hC
    have := hB.2 C hC
    omega
  · have := hA.2 C hC
    have := hB.2 C hC
    omega

end CutBasics

section XY
variable {V : Type} [Fintype V] [DecidableEq V]

theorem bgh_isCut_sep {S B : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (h : ¬ (x ∈ B ↔ y ∈ B)) : IsCut S B := by
  by_cases h1 : x ∈ B
  · exact bgh_isCut_of hx h1 hy (fun h2 => h ⟨fun _ => h2, fun _ => h1⟩)
  · have h2 : y ∈ B := by
      by_contra h2
      exact h ⟨fun h' => absurd h' h1, fun h' => absurd h' h2⟩
    exact bgh_isCut_of hy h2 hx h1

theorem bgh_isCut_pair {B : Finset V} {x y : V} (h : IsCut {x, y} B) : ¬ (x ∈ B ↔ y ∈ B) := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := h
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hp hq
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  rcases hp2 with rfl | rfl <;> rcases hq1 with rfl | rfl <;> tauto

variable {N : Type} [Fintype N]

theorem bgh_terms_eq {G : WGraph V} {μ : Finset V} {K : Carcass V N} (hK : IsSkeleton G μ K)
    {a d : N} {x : V} (hx : x ∈ K.terms a) (hx' : x ∈ K.terms d) : a = d := by
  obtain ⟨s, -, hs⟩ := hK.2.2.2.1 a ⟨x, hx⟩
  obtain ⟨s', -, hs'⟩ := hK.2.2.2.1 d ⟨x, hx'⟩
  refine hK.2.2.2.2.2.1 a d ⟨x, hx⟩ ?_
  rw [hs] at hx
  rw [hs'] at hx'
  rw [hs, hs']
  simp only [Finset.mem_filter] at hx hx'
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun A hA => ?_⟩
    have h1 := hx.2 A hA
    have h2 := hx'.2 A hA
    have h3 := h A hA
    tauto
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun A hA => ?_⟩
    have h1 := hx.2 A hA
    have h2 := hx'.2 A hA
    have h3 := h A hA
    tauto

theorem bgh_exists_sep {G : WGraph V} {μ : Finset V} {K : Carcass V N} (hK : IsSkeleton G μ K)
    {a b : N} (hab : a ≠ b) {x y : V} (hx : x ∈ K.terms a) (hy : y ∈ K.terms b) :
    ∃ D, IsMincut G μ D ∧ ¬ (x ∈ D ↔ y ∈ D) := by
  by_contra hcon
  push_neg at hcon
  apply hab
  obtain ⟨s, -, hs⟩ := hK.2.2.2.1 a ⟨x, hx⟩
  obtain ⟨s', -, hs'⟩ := hK.2.2.2.1 b ⟨y, hy⟩
  refine hK.2.2.2.2.2.1 a b ⟨x, hx⟩ ?_
  rw [hs] at hx
  rw [hs'] at hy
  rw [hs, hs']
  simp only [Finset.mem_filter] at hx hy
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun A hA => ?_⟩
    have h1 := hx.2 A hA
    have h2 := hy.2 A hA
    have h3 := h A hA
    have h4 := hcon A hA
    tauto
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun A hA => ?_⟩
    have h1 := hx.2 A hA
    have h2 := hy.2 A hA
    have h3 := h A hA
    have h4 := hcon A hA
    tauto

theorem bgh_xy_iff {G : WGraph V} {μ : Finset V} {K : Carcass V N} (hK : IsSkeleton G μ K)
    {a b : N} (hab : a ≠ b) {x y : V} (hx : x ∈ K.terms a) (hy : y ∈ K.terms b) (B : Finset V) :
    IsMincut G {x, y} B ↔ (IsMincut G μ B ∧ ¬ (x ∈ B ↔ y ∈ B)) := by
  have hxμ : x ∈ μ := hK.2.1 a hx
  have hyμ : y ∈ μ := hK.2.1 b hy
  have pairCut : ∀ E : Finset V, ¬ (x ∈ E ↔ y ∈ E) → IsCut {x, y} E := fun E hE =>
    bgh_isCut_sep (by simp) (by simp) hE
  constructor
  · intro hB
    have hsep := bgh_isCut_pair hB.1
    obtain ⟨D, hD, hDsep⟩ := bgh_exists_sep hK hab hx hy
    refine ⟨⟨bgh_isCut_sep hxμ hyμ hsep, fun E hE => ?_⟩, hsep⟩
    exact (hB.2 D (pairCut D hDsep)).trans (hD.2 E hE)
  · rintro ⟨hB, hsep⟩
    exact ⟨pairCut B hsep, fun E hE => hB.2 E (bgh_isCut_sep hxμ hyμ (bgh_isCut_pair hE))⟩

end XY

section Sides
variable {N : Type} [Fintype N]

theorem bgh_reach_del (H : SimpleGraph N) (u w : N) : ∀ {p q : N}, H.Walk p q →
    (H.deleteEdges {s(u, w)}).Reachable p q ∨ (H.deleteEdges {s(u, w)}).Reachable p u ∨
      (H.deleteEdges {s(u, w)}).Reachable p w := by
  intro p q walk
  induction walk with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons p p2 q h _ ih =>
    by_cases he : s(p, p2) = s(u, w)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl (SimpleGraph.Reachable.refl _))
      · exact Or.inr (Or.inr (SimpleGraph.Reachable.refl _))
    · have hadj : (H.deleteEdges {s(u, w)}).Adj p p2 := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨h, by simpa using he⟩
      rcases ih with h1 | h1 | h1
      · exact Or.inl (hadj.reachable.trans h1)
      · exact Or.inr (Or.inl (hadj.reachable.trans h1))
      · exact Or.inr (Or.inr (hadj.reachable.trans h1))

theorem bgh_two (H : SimpleGraph N) (hc : ∀ p q, H.Reachable p q) (u w p : N) :
    (H.deleteEdges {s(u, w)}).Reachable p u ∨ (H.deleteEdges {s(u, w)}).Reachable p w := by
  obtain ⟨walk⟩ := hc p u
  rcases bgh_reach_del H u w walk with h | h | h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

theorem bgh_three (H : SimpleGraph N) (hc : ∀ p q, H.Reachable p q) (u w p q r : N) :
    (H.deleteEdges {s(u, w)}).Reachable p q ∨ (H.deleteEdges {s(u, w)}).Reachable q r ∨
      (H.deleteEdges {s(u, w)}).Reachable p r := by
  rcases bgh_two H hc u w p with hp | hp <;> rcases bgh_two H hc u w q with hq | hq <;>
    rcases bgh_two H hc u w r with hr | hr
  · exact Or.inl (hp.trans hq.symm)
  · exact Or.inl (hp.trans hq.symm)
  · exact Or.inr (Or.inr (hp.trans hr.symm))
  · exact Or.inr (Or.inl (hq.trans hr.symm))
  · exact Or.inr (Or.inl (hq.trans hr.symm))
  · exact Or.inr (Or.inr (hp.trans hr.symm))
  · exact Or.inl (hp.trans hq.symm)
  · exact Or.inl (hp.trans hq.symm)

theorem bgh_sides {H : SimpleGraph N} (hH : H.Connected) {C : Set (Sym2 N)}
    (hC : IsCanonicalCut H C) (p q r : N) :
    SameSide H C p q ∨ SameSide H C q r ∨ SameSide H C p r := by
  unfold SameSide
  rcases hC with ⟨e, -, rfl⟩ | ⟨e₁, e₂, he₁, -, -, hcyc, -, rfl⟩
  · induction e using Sym2.ind with
    | _ u w => exact bgh_three H (fun p q => hH.preconnected p q) u w p q r
  · have hnb : ¬ H.IsBridge e₁ := by
      rw [SimpleGraph.isBridge_iff_forall_cycle_notMem he₁]
      obtain ⟨u, cyc, hcy, h1, -⟩ := hcyc
      intro h
      exact h cyc hcy h1
    have hc1 : ∀ p q, (H.deleteEdges {e₁}).Reachable p q := by
      induction e₁ using Sym2.ind with
      | _ u₁ w₁ =>
        rw [SimpleGraph.isBridge_iff, not_not] at hnb
        have aux : ∀ p, (H.deleteEdges {s(u₁, w₁)}).Reachable p u₁ := by
          intro p
          rcases bgh_two H (fun p q => hH.preconnected p q) u₁ w₁ p with h | h
          · exact h
          · exact h.trans hnb.symm
        intro p q
        exact (aux p).trans (aux q).symm
    have hset : ({e₁, e₂} : Set (Sym2 N)) = {e₁} ∪ {e₂} :=
      Set.insert_eq _ _
    rw [hset, ← SimpleGraph.deleteEdges_deleteEdges]
    induction e₂ using Sym2.ind with
    | _ u w => exact bgh_three _ hc1 u w p q r

variable {V : Type} [Fintype V] [DecidableEq V]

theorem bgh_mem_iff {G : WGraph V} {μ : Finset V} {K : Carcass V N} (hK : IsSkeleton G μ K)
    {A : Finset V} {C : Set (Sym2 N)} {c₀ : N}
    (hc₀ : sideTerms K C c₀ = ((A ∩ μ : Finset V) : Set V)) {d : N} {s : V}
    (hs : s ∈ K.terms d) : s ∈ A ↔ SameSide K.H C c₀ d := by
  constructor
  · intro h
    have h1 : s ∈ sideTerms K C c₀ := by
      rw [hc₀]
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨h, hK.2.1 d hs⟩)
    obtain ⟨d', hd', hs'⟩ := h1
    rw [bgh_terms_eq hK hs hs']
    exact hd'
  · intro h
    have h1 : s ∈ ((A ∩ μ : Finset V) : Set V) := by
      rw [← hc₀]
      exact ⟨d, h, hs⟩
    exact (Finset.mem_inter.mp (Finset.mem_coe.mp h1)).1

end Sides

section T24
variable {V : Type} [Fintype V] [DecidableEq V]

theorem bgh_core {G : WGraph V} {S A B A' : Finset V} (hA : IsMincut G S A)
    (hB : IsMincut G S B) (hA' : IsMincut G S A') (hAB : A ∩ S = B ∩ S) {p q : V}
    (hp : p ∈ S) (hpA : p ∈ A) (hpA' : p ∈ A') (hq : q ∈ S) (hqA : q ∉ A) (hqA' : q ∉ A') :
    IsMincut G S (B ∪ (A' ∩ A)) ∧ (B ∪ (A' ∩ A)) ∩ S = A ∩ S := by
  have hBS : ∀ z ∈ S, (z ∈ B ↔ z ∈ A) := by
    intro z hz
    have := Finset.ext_iff.mp hAB z
    simp only [Finset.mem_inter, hz, and_true] at this
    exact this.symm
  have hpB : p ∈ B := (hBS p hp).2 hpA
  have hqB : q ∉ B := fun h => hqA ((hBS q hq).1 h)
  have h1 := (bgh_uncross hA' hA (bgh_isCut_of hp (by simp [hpA, hpA']) hq (by simp [hqA]))
    (bgh_isCut_of hp (by simp [hpA]) hq (by simp [hqA, hqA']))).1
  have h2 := (bgh_uncross hB h1 (bgh_isCut_of hp (by simp [hpA, hpA', hpB]) hq (by simp [hqA]))
    (bgh_isCut_of hp (by simp [hpB]) hq (by simp [hqA, hqB]))).2
  refine ⟨h2, ?_⟩
  ext z
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hz⟩
    · exact ⟨(hBS z hz).1 h, hz⟩
    · exact ⟨h.2, hz⟩
  · rintro ⟨h, hz⟩
    exact ⟨Or.inl ((hBS z hz).2 h), hz⟩

theorem bgh_claim {G : WGraph V} {S A B A' : Finset V} (hA : IsMincut G S A)
    (hB : IsMincut G S B) (hA' : IsMincut G S A') (hAB : A ∩ S = B ∩ S) {x y : V}
    (hxA : x ∈ A) (hyA : y ∈ A) (hxB : x ∉ B) (hyB : y ∉ B) (hx : x ∈ A') (hy : y ∉ A') :
    ∃ X, IsMincut G S X ∧ X ∩ S = A ∩ S ∧ ¬ (x ∈ X ↔ y ∈ X) := by
  have d1 : ∀ p q, p ∈ S → p ∈ A → p ∈ A' → q ∈ S → q ∉ A → q ∉ A' →
      ∃ X, IsMincut G S X ∧ X ∩ S = A ∩ S ∧ ¬ (x ∈ X ↔ y ∈ X) := by
    intro p q hp hpA hpA' hq hqA hqA'
    obtain ⟨h1, h2⟩ := bgh_core hA hB hA' hAB hp hpA hpA' hq hqA hqA'
    refine ⟨_, h1, h2, ?_⟩
    simp [hxA, hyA, hxB, hyB, hx, hy]
  have d2 : ∀ p q, p ∈ S → p ∈ A → p ∉ A' → q ∈ S → q ∉ A → q ∈ A' →
      ∃ X, IsMincut G S X ∧ X ∩ S = A ∩ S ∧ ¬ (x ∈ X ↔ y ∈ X) := by
    intro p q hp hpA hpA' hq hqA hqA'
    obtain ⟨h1, h2⟩ := bgh_core hA hB (bgh_isMincut_compl hA') hAB hp hpA
      (by simp [hpA']) hq hqA (by simp [hqA'])
    refine ⟨_, h1, h2, ?_⟩
    simp [hxA, hyA, hxB, hyB, hx, hy]
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hA.1
  obtain ⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩ := hA'.1
  simp only [Finset.mem_inter, Finset.mem_sdiff] at hp hq hp' hq'
  by_cases e1 : p ∈ A' <;> by_cases e2 : q ∈ A'
  · by_cases e3 : q' ∈ A
    · exact d2 q' q hq'.1 e3 hq'.2 hq.1 hq.2 e2
    · exact d1 p q' hp.2 hp.1 e1 hq'.1 e3 hq'.2
  · exact d1 p q hp.2 hp.1 e1 hq.1 hq.2 e2
  · exact d2 p q hp.2 hp.1 e1 hq.1 hq.2 e2
  · by_cases e3 : p' ∈ A
    · exact d1 p' q hp'.2 e3 hp'.1 hq.1 hq.2 e2
    · exact d2 p p' hp.2 hp.1 e1 hp'.2 e3 hp'.1

theorem bgh_normalize {G : WGraph V} {S A : Finset V} {S₁ : Set V} (hS₁ : S₁ ⊆ (S : Set V))
    (hA : IsMincut G S A) (hi : InducesSide S A S₁) :
    ∃ A₀, IsMincut G S A₀ ∧ ((A₀ ∩ S : Finset V) : Set V) = S₁ ∧
      ∀ z, (OnSide S A S₁ z ↔ z ∈ A₀) := by
  by_cases h : ((A ∩ S : Finset V) : Set V) = S₁
  · exact ⟨A, hA, h, fun z => by simp [OnSide, h]⟩
  · have h' : ((A ∩ S : Finset V) : Set V) = (S : Set V) \ S₁ := hi.resolve_left h
    refine ⟨Aᶜ, bgh_isMincut_compl hA, ?_, fun z => (iff_false_right h).trans Finset.mem_compl.symm⟩
    ext z
    have hz := Set.ext_iff.mp h' z
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, Set.mem_sdiff] at hz
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_compl]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact h1 (hz.2 ⟨h2, h3⟩).1
    · intro h3
      have h2 : z ∈ S := hS₁ h3
      exact ⟨fun h1 => (hz.1 ⟨h1, h2⟩).2 h3, h2⟩

end T24

theorem bgh_thm24 {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (S : Finset V)
    {N : Type} [Fintype N] (K : Carcass V N) (hK : IsSkeleton G S K)
    (u v : V) (C : Set (Sym2 N))
    (hd : DistinguishedByCut G S K C u ∨ DistinguishedByCut G S K C v)
    (hns : ∀ A : Finset V, Represents G S K C A → (u ∈ A ↔ v ∈ A)) :
    SEquiv G S u v := by
  have key : ∃ A B : Finset V, IsMincut G S A ∧ IsMincut G S B ∧ A ∩ S = B ∩ S ∧
      (∀ X, IsMincut G S X → X ∩ S = A ∩ S → (u ∈ X ↔ v ∈ X)) ∧ u ∈ A ∧ u ∉ B := by
    have gen : ∀ w, DistinguishedByCut G S K C w → ∃ A B : Finset V, IsMincut G S A ∧
        IsMincut G S B ∧ A ∩ S = B ∩ S ∧
        (∀ X, IsMincut G S X → X ∩ S = A ∩ S → (u ∈ X ↔ v ∈ X)) ∧ w ∈ A ∧ w ∉ B := by
      rintro w ⟨c, A, B, hA, hB, hiA, hiB, hoA, hoB⟩
      have hsub : sideTerms K C c ⊆ (S : Set V) := by
        rintro s ⟨d, -, hs⟩
        exact hK.2.1 d hs
      obtain ⟨A₀, hA₀, hA₀S, hA₀o⟩ := bgh_normalize hsub hA hiA
      obtain ⟨B₀, hB₀, hB₀S, hB₀o⟩ := bgh_normalize hsub hB hiB
      refine ⟨A₀, B₀, hA₀, hB₀, Finset.coe_injective (hA₀S.trans hB₀S.symm), ?_,
        (hA₀o w).1 hoA, fun h => hoB ((hB₀o w).2 h)⟩
      intro X hX hXS
      exact hns X ⟨hX, c, by rw [hXS, hA₀S]⟩
    rcases hd with hd | hd
    · exact gen u hd
    · obtain ⟨A, B, hA, hB, hAB, hX, h1, h2⟩ := gen v hd
      refine ⟨A, B, hA, hB, hAB, hX, (hX A hA rfl).2 h1, fun h => h2 ((hX B hB hAB.symm).1 h)⟩
  obtain ⟨A, B, hA, hB, hAB, hX, huA, huB⟩ := key
  have hvA : v ∈ A := (hX A hA rfl).1 huA
  have hvB : v ∉ B := fun h => huB ((hX B hB hAB.symm).2 h)
  intro A' hA'
  by_contra hne
  by_cases hu : u ∈ A'
  · have hv : v ∉ A' := fun h => hne ⟨fun _ => h, fun _ => hu⟩
    obtain ⟨X, hX1, hX2, hX3⟩ := bgh_claim hA hB hA' hAB huA hvA huB hvB hu hv
    exact hX3 (hX X hX1 hX2)
  · have hv : v ∈ A' := by
      by_contra h
      exact hne ⟨fun h' => absurd h' hu, fun h' => absurd h' h⟩
    obtain ⟨X, hX1, hX2, hX3⟩ := bgh_claim hA hB hA' hAB hvA huA hvB huB hv hu
    exact hX3 (hX X hX1 hX2).symm

theorem bgh_sigma {V : Type} [Fintype V] [DecidableEq V] (P : Finset V → Prop) :
    ∃ σ : V → ℕ, (∀ v, 1 ≤ σ v ∧ σ v ≤ Fintype.card V) ∧
      (∀ u v, σ u < σ v → ∃ A, P A ∧ u ∈ A ∧ v ∉ A) ∧
      (∀ u v, σ u = σ v ↔ ∀ A, P A → (u ∈ A ↔ v ∈ A)) := by
  classical
  let le : V → V → Prop := fun u v => ∀ A, P A → v ∈ A → u ∈ A
  let E : V → V → Prop := fun u v => ∀ A, P A → (u ∈ A ↔ v ∈ A)
  have Erefl : ∀ u, E u u := fun u A _ => Iff.rfl
  have Esymm : ∀ {u v}, E u v → E v u := fun h A hA => (h A hA).symm
  have Etrans : ∀ {u v w}, E u v → E v w → E u w :=
    fun h1 h2 A hA => (h1 A hA).trans (h2 A hA)
  let st : Setoid V := ⟨E, ⟨Erefl, Esymm, Etrans⟩⟩
  let r : V → V := fun u => (Quotient.mk st u).out
  have hr1 : ∀ u, E (r u) u := fun u => Quotient.exact (Quotient.out_eq (Quotient.mk st u))
  have hr2 : ∀ u v, E u v → r u = r v := by
    intro u v h
    have : Quotient.mk st u = Quotient.mk st v := Quotient.sound h
    show (Quotient.mk st u).out = (Quotient.mk st v).out
    rw [this]
  let idx : V → ℕ := fun w => ((Fintype.equivFin V w : Fin _) : ℕ)
  have hidx : ∀ u v, idx u = idx v → u = v :=
    fun u v h => (Fintype.equivFin V).injective (Fin.ext h)
  let n : V → ℕ := fun u => (Finset.univ.filter (fun w => le w u)).card
  let key : V → ℕ ×ₗ ℕ := fun u => toLex (n u, idx (r u))
  have ha : ∀ u v, E u v → key u = key v := by
    intro u v h
    have h1 : n u = n v := by
      show (Finset.univ.filter (fun w => le w u)).card = (Finset.univ.filter (fun w => le w v)).card
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hw A hA hv => hw A hA ((h A hA).2 hv), fun hw A hA hu => hw A hA ((h A hA).1 hu)⟩
    show toLex (n u, idx (r u)) = toLex (n v, idx (r v))
    rw [h1, hr2 u v h]
  have hb : ∀ u v, key u = key v → E u v := by
    intro u v h
    have h2 : idx (r u) = idx (r v) := congrArg (fun k => (ofLex k).2) h
    have h3 : r u = r v := hidx _ _ h2
    have h4 : E (r u) v := by
      rw [h3]
      exact hr1 v
    exact Etrans (Esymm (hr1 u)) h4
  have hc : ∀ u v, le u v → key u ≤ key v := by
    intro u v h
    have hsub : Finset.univ.filter (fun w => le w u) ⊆ Finset.univ.filter (fun w => le w v) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact fun A hA hv => hw A hA (h A hA hv)
    rcases (Finset.card_le_card hsub).lt_or_eq with hlt | heq
    · exact Prod.Lex.toLex_le_toLex.2 (Or.inl hlt)
    · have hEq := Finset.eq_of_subset_of_card_le hsub heq.ge
      have hv : v ∈ Finset.univ.filter (fun w => le w v) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun A _ hv => hv
      rw [← hEq] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact (ha u v (fun A hA => ⟨hv A hA, h A hA⟩)).le
  let σ : V → ℕ := fun u => (Finset.univ.filter (fun w => key w ≤ key u)).card
  have hmono : ∀ u v, key u ≤ key v → σ u ≤ σ v := by
    intro u v h
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.trans h
  have hstrict : ∀ u v, key u < key v → σ u < σ v := by
    intro u v h
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun heq => ?_⟩
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.trans h.le
    · have hv : v ∈ Finset.univ.filter (fun w => key w ≤ key v) := by simp
      rw [← heq] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact absurd hv (not_le.2 h)
  refine ⟨σ, fun v => ⟨?_, ?_⟩, ?_, ?_⟩
  · apply Finset.card_pos.2
    exact ⟨v, by simp⟩
  · exact Finset.card_le_univ _
  · intro u v hlt
    have hk : ¬ key v ≤ key u := fun h => absurd (hmono v u h) (not_le.2 hlt)
    have hnle : ¬ le v u := fun h => hk (hc v u h)
    by_contra hcon
    apply hnle
    intro A hA huA
    by_contra hvA
    exact hcon ⟨A, hA, huA, hvA⟩
  · intro u v
    constructor
    · intro h
      apply hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact absurd h (hstrict u v h').ne
      · exact absurd h (hstrict v u h').ne'
    · intro h
      have := ha u v h
      show (Finset.univ.filter (fun w => key w ≤ key u)).card =
        (Finset.univ.filter (fun w => key w ≤ key v)).card
      rw [this]

theorem bgh_path_loop {N : Type} {H : SimpleGraph N} {a b : N} (w : H.Walk a b) (hab : a = b)
    (hp : w.IsPath) : w.edges = [] := by
  subst hab
  cases w with
  | nil => rfl
  | cons h p =>
    exfalso
    have := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at this
    exact this.1 p.end_mem_support

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (hG : G.Connected) (μ : Finset V) (hμ : IsNode G μ) (hμ2 : 2 ≤ μ.card)
    {N : Type} [Fintype N] (K : Carcass V N) (hK : IsCarcass G μ K) (c γ : N)
    (hf : IsTreeEdge K.H s(c, γ)) :
    ∃ σ : V → ℕ, (∀ v, 1 ≤ σ v ∧ σ v ≤ Fintype.card V) ∧ IsSigma G μ K c γ σ := by
  have hsk := hK.1
  have hC : IsCanonicalCut K.H {s(c, γ)} := Or.inl ⟨_, hf, rfl⟩
  have hconn : ∀ p q, K.H.Reachable p q := fun p q => hsk.1.1.preconnected p q
  have hbridge : ¬ (K.H.deleteEdges {s(c, γ)}).Reachable c γ := by
    have : K.H.IsBridge s(c, γ) := by
      rw [SimpleGraph.isBridge_iff_forall_cycle_notMem hf.1]
      exact fun u p hp he => hf.2 ⟨u, p, hp, he⟩
    exact SimpleGraph.isBridge_iff.1 this
  have hdist : ∀ u, s(c, γ) ∈ projEdges K u → DistinguishedByCut G μ K {s(c, γ)} u := by
    intro u hu
    by_cases hst : Stretched G μ u
    · obtain ⟨-, -, hall⟩ := hK.2.2.1 u hst
      obtain ⟨h1, h2⟩ := hall _ hC
      exact h1.2 (h2.2 ⟨_, rfl, hu⟩)
    · obtain ⟨heq, -⟩ := hK.2.2.2.1 u hst
      exfalso
      obtain ⟨w, hw, he⟩ := hu
      rw [bgh_path_loop w heq hw.1] at he
      simp at he
  obtain ⟨σ, h1, h2, h3⟩ := bgh_sigma (fun A : Finset V => IsMincut G μ A ∧
    ((A ∩ μ : Finset V) : Set V) = compTerms K (subSkel K c γ))
  refine ⟨σ, h1, ?_⟩
  intro u v hu hv
  refine ⟨fun hlt => ?_, ?_⟩
  · obtain ⟨A, ⟨hA1, hA2⟩, hA3, hA4⟩ := h2 u v hlt
    exact ⟨A, hA1, hA2, hA3, hA4⟩
  · rw [h3]
    constructor
    · intro hE
      refine bgh_thm24 G μ K hsk u v {s(c, γ)} (Or.inl (hdist u hu)) ?_
      rintro A ⟨hA, c₀, hc₀⟩
      rcases bgh_two K.H hconn c γ c₀ with h | h
      · have hcomp : (((Aᶜ ∩ μ : Finset V) : Finset V) : Set V) = compTerms K (subSkel K c γ) := by
          ext s
          simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_compl]
          constructor
          · rintro ⟨hsA, hsμ⟩
            obtain ⟨d, hd⟩ := hsk.2.2.2.2.1 s hsμ
            have hsd : s ∈ K.terms d := by
              rw [hd]
              simp only [Finset.mem_filter]
              exact ⟨hsμ, fun _ _ => Iff.rfl⟩
            rcases bgh_two K.H hconn c γ d with h' | h'
            · exfalso
              apply hsA
              have : s ∈ sideTerms K {s(c, γ)} c₀ := ⟨d, h.trans h'.symm, hsd⟩
              rw [hc₀] at this
              exact (Finset.mem_inter.mp (Finset.mem_coe.mp this)).1
            · exact ⟨d, h'.symm, hsd⟩
          · rintro ⟨d, hγd, hsd⟩
            refine ⟨fun hsA => ?_, hsk.2.1 d hsd⟩
            have h4 := (bgh_mem_iff hsk hc₀ hsd).1 hsA
            exact hbridge (h.symm.trans (h4.trans (SimpleGraph.Reachable.symm hγd)))
        have := hE Aᶜ ⟨bgh_isMincut_compl hA, hcomp⟩
        simp only [Finset.mem_compl] at this
        exact not_iff_not.1 this
      · refine hE A ⟨hA, ?_⟩
        rw [← hc₀]
        ext s
        constructor
        · rintro ⟨d, hd, hs⟩
          exact ⟨d, (SimpleGraph.Reachable.symm h).trans hd, hs⟩
        · rintro ⟨d, hd, hs⟩
          exact ⟨d, h.trans hd, hs⟩
    · intro hS A hA
      exact hS A hA.1
