-- Prove2me | solution 1 for BeyondGomoryHu.Units.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:39:13.357613+00:00
-- url     : https://prove2.me/submissions/8e1d4796-4332-459d-b563-3ddf211dd8fd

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

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (hG : G.Connected) (μ : Finset V) (hμ : IsNode G μ) (hμ2 : 2 ≤ μ.card)
    {N : Type} [Fintype N] (K : Carcass V N) (hK : IsCarcass G μ K)
    (a b : N) (hab : a ≠ b) (x y : V) (hx : x ∈ K.terms a) (hy : y ∈ K.terms b) (u v : V)
    (hu : ∀ t ∈ μ, ¬ SameUnit G x y u t) (hv : ∀ t ∈ μ, ¬ SameUnit G x y v t) :
    SameUnit G x y u v ↔ SEquiv G μ u v := by
  have hiff := bgh_xy_iff hK.1 hab hx hy
  have hxμ : x ∈ μ := hK.1.2.1 a hx
  have hyμ : y ∈ μ := hK.1.2.1 b hy
  have half : ∀ u v : V, (∀ t ∈ μ, ¬ SameUnit G x y u t) → SameUnit G x y u v →
      ∀ A, IsMincut G μ A → u ∈ A → v ∉ A → x ∉ A → y ∉ A → False := by
    intro u v hu h A hA huA hvA hxA hyA
    obtain ⟨t, ht⟩ := hA.1.1
    simp only [Finset.mem_inter] at ht
    have h1 := hu t ht.2
    unfold SameUnit SEquiv at h1
    push_neg at h1
    obtain ⟨B, hB, hBsep⟩ := h1
    have h2 : ∃ B₁, IsMincut G {x, y} B₁ ∧ u ∈ B₁ ∧ t ∉ B₁ := by
      rcases hBsep with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨B, hB, e1, e2⟩
      · exact ⟨Bᶜ, bgh_isMincut_compl hB, by simp [e1], by simp [e2]⟩
    obtain ⟨B₁, hB₁, huB₁, htB₁⟩ := h2
    have hvB₁ : v ∈ B₁ := (h B₁ hB₁).1 huB₁
    obtain ⟨hB₁μ, hsep⟩ := (hiff B₁).1 hB₁
    have hc := bgh_isMincut_compl hB₁μ
    have hcut1 : IsCut μ (B₁ᶜ ∩ A) := bgh_isCut_of ht.2 (by simp [htB₁, ht.1]) hxμ (by simp [hxA])
    have hcut2 : IsCut μ (B₁ᶜ ∪ A) := by
      by_cases hxB : x ∈ B₁
      · exact bgh_isCut_of ht.2 (by simp [ht.1]) hxμ (by simp [hxA, hxB])
      · have hyB : y ∈ B₁ := by
          by_contra h'
          exact hsep ⟨fun h'' => absurd h'' hxB, fun h'' => absurd h'' h'⟩
        exact bgh_isCut_of ht.2 (by simp [ht.1]) hyμ (by simp [hyA, hyB])
    have hU := (bgh_uncross hc hA hcut1 hcut2).2
    have hU2 : IsMincut G {x, y} (B₁ᶜ ∪ A) := by
      refine (hiff _).2 ⟨hU, ?_⟩
      simp only [Finset.mem_union, Finset.mem_compl, hxA, hyA, or_false]
      tauto
    have h3 := (h _ hU2).1 (by simp [huA])
    simp [hvA, hvB₁] at h3
  have half' : ∀ u v : V, (∀ t ∈ μ, ¬ SameUnit G x y u t) → (∀ t ∈ μ, ¬ SameUnit G x y v t) →
      SameUnit G x y u v → ∀ A, IsMincut G μ A → u ∈ A → v ∉ A → False := by
    intro u v hu hv h A hA huA hvA
    by_cases hsep : (x ∈ A ↔ y ∈ A)
    · by_cases hxA : x ∈ A
      · exact half v u hv (fun B hB => (h B hB).symm) Aᶜ (bgh_isMincut_compl hA) (by simp [hvA])
          (by simp [huA]) (by simp [hxA]) (by simp [hsep.1 hxA])
      · exact half u v hu h A hA huA hvA hxA (fun h' => hxA (hsep.2 h'))
    · have := (h A ((hiff A).2 ⟨hA, hsep⟩)).1 huA
      exact hvA this
  constructor
  · intro h A hA
    by_contra hne
    by_cases huA : u ∈ A
    · exact half' u v hu hv h A hA huA (fun h' => hne ⟨fun _ => h', fun _ => huA⟩)
    · have hvA : v ∈ A := by
        by_contra h'
        exact hne ⟨fun h'' => absurd h'' huA, fun h'' => absurd h'' h'⟩
      exact half' v u hv hu (fun B hB => (h B hB).symm) A hA hvA huA
  · intro h B hB
    exact h B ((hiff B).1 hB).1
