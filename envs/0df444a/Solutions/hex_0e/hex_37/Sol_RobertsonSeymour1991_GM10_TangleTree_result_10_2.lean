-- Prove2me | solution 1 for RobertsonSeymour1991.GM10.TangleTree.result_10_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:25:59.115913+00:00
-- url     : https://prove2.me/submissions/cbce6a27-437d-404e-9b18-63a1a4747f4b

import Mathlib
import Definitions.hex_ed.hex_f7.Def_RobertsonSeymour1991_GM10_TangleTree_Hypergraph
import Definitions.hex_82.hex_29.Def_RobertsonSeymour1991_GM10_TangleTree_Tangle
import Definitions.hex_ac.hex_78.Def_RobertsonSeymour1991_GM10_TangleTree_TieBreaker

set_option autoImplicit false

namespace RobertsonSeymour1991.GM10.TangleTree

open RobertsonSeymour1991.GM10.TangleTree.Hypergraph

variable {V E : Type}

lemma sub_eq_iff {G : Hypergraph V E} (A B : G.Sub) :
    A = B ↔ A.verts = B.verts ∧ A.edges = B.edges := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; exact Sub.ext h1 h2

lemma sep_swap {G : Hypergraph V E} {A B : G.Sub} (h : IsSeparation A B) : IsSeparation B A := by
  obtain ⟨hu, hi⟩ := h
  rw [sub_eq_iff] at hu
  refine ⟨?_, ?_⟩
  · rw [sub_eq_iff]
    exact ⟨by rw [← hu.1]; exact Set.union_comm _ _, by rw [← hu.2]; exact Set.union_comm _ _⟩
  · rw [Set.inter_comm]; exact hi

lemma lam_swap {G : Hypergraph V E} {Λ : Type} [LinearOrder Λ] {lam : G.Sub × G.Sub → Λ}
    (hlam : G.IsTieBreaker lam) {A B : G.Sub} (h : IsSeparation A B) : lam (B, A) = lam (A, B) :=
  (hlam.1 B A A B (sep_swap h) h).2 (Or.inr rfl)

lemma top_of_sep {G : Hypergraph V E} {A B : G.Sub} (h : IsSeparation A B) :
    A.verts ∪ B.verts = Set.univ ∧ A.edges ∪ B.edges = Set.univ := by
  have := h.1; rw [sub_eq_iff] at this; exact this

lemma order_symm {G : Hypergraph V E} (A B : G.Sub) : order A B = order B A := by
  show (A.verts ∩ B.verts).ncard = (B.verts ∩ A.verts).ncard
  rw [Set.inter_comm]

lemma cover3 {G : Hypergraph V E} {𝒯 : Set (G.Sub × G.Sub)}
    (h3 : ∀ p₁ ∈ 𝒯, ∀ p₂ ∈ 𝒯, ∀ p₃ ∈ 𝒯, (p₁.1.union p₂.1).union p₃.1 ≠ Sub.top G)
    {p q r : G.Sub × G.Sub} (hp : p ∈ 𝒯) (hq : q ∈ 𝒯) (hr : r ∈ 𝒯)
    (hv : ∀ x, x ∈ p.1.verts ∨ x ∈ q.1.verts ∨ x ∈ r.1.verts)
    (he : ∀ x, x ∈ p.1.edges ∨ x ∈ q.1.edges ∨ x ∈ r.1.edges) : False := by
  apply h3 p hp q hq r hr
  rw [sub_eq_iff]
  constructor
  · show (p.1.verts ∪ q.1.verts) ∪ r.1.verts = Set.univ
    rw [Set.eq_univ_iff_forall]; intro x; have := hv x
    simp only [Set.mem_union]; tauto
  · show (p.1.edges ∪ q.1.edges) ∪ r.1.edges = Set.univ
    rw [Set.eq_univ_iff_forall]; intro x; have := he x
    simp only [Set.mem_union]; tauto

/-- A piece `C` of `A = C ∪ D` together with `B ∪ D` is a separation. -/
lemma sep_piece {G : Hypergraph V E} {A B C D : G.Sub} (hAB : IsSeparation A B)
    (hCD : C.union D = A) (hdisj : C.edges ∩ D.edges = ∅) : IsSeparation C (B.union D) := by
  have t := top_of_sep hAB
  have hi : A.edges ∩ B.edges = ∅ := hAB.2
  rw [sub_eq_iff] at hCD
  change C.verts ∪ D.verts = A.verts ∧ C.edges ∪ D.edges = A.edges at hCD
  refine ⟨?_, ?_⟩
  · rw [sub_eq_iff]
    constructor
    · show C.verts ∪ (B.verts ∪ D.verts) = Set.univ
      rw [Set.eq_univ_iff_forall]; intro x
      have h1 : x ∈ A.verts ∪ B.verts := by rw [t.1]; trivial
      rw [← hCD.1] at h1
      simp only [Set.mem_union] at h1 ⊢; tauto
    · show C.edges ∪ (B.edges ∪ D.edges) = Set.univ
      rw [Set.eq_univ_iff_forall]; intro x
      have h1 : x ∈ A.edges ∪ B.edges := by rw [t.2]; trivial
      rw [← hCD.2] at h1
      simp only [Set.mem_union] at h1 ⊢; tauto
  · show C.edges ∩ (B.edges ∪ D.edges) = ∅
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨h1, h2 | h2⟩
    · have : x ∈ A.edges ∩ B.edges := ⟨by rw [← hCD.2]; exact Or.inl h1, h2⟩
      rw [hi] at this; exact this
    · have : x ∈ C.edges ∩ D.edges := ⟨h1, h2⟩
      rw [hdisj] at this; exact this

lemma ord_le {G : Hypergraph V E} {Λ : Type} [LinearOrder Λ] {lam : G.Sub × G.Sub → Λ}
    (hlam : G.IsTieBreaker lam) {A B C D : G.Sub} (hAB : IsSeparation A B)
    (hCD : IsSeparation C D) (h : lam (A, B) < lam (C, D)) : order A B ≤ order C D := by
  by_contra hn
  push Not at hn
  exact absurd (hlam.2.2 C D A B hCD hAB hn) (not_lt.2 h.le)

lemma main102 [Finite V] [Finite E] (G : Hypergraph V E)
    (θ₁ θ₂ : ℕ) (𝒯₁ 𝒯₂ : Set (G.Sub × G.Sub))
    (h₁ : G.IsTangle θ₁ 𝒯₁) (h₂ : G.IsTangle θ₂ 𝒯₂)
    {Λ : Type} [LinearOrder Λ] (lam : G.Sub × G.Sub → Λ) (hlam : G.IsTieBreaker lam)
    (A B : G.Sub) (hAB : Hypergraph.IsDistinction lam 𝒯₁ 𝒯₂ A B) :
    Hypergraph.IsDoublyRobust lam A B := by
  obtain ⟨_, hs1, ht1, h31, _⟩ := h₁
  obtain ⟨_, hs2, ht2, h32, _⟩ := h₂
  obtain ⟨hs, ⟨hd1, hd2⟩, hmin⟩ := hAB
  have hBA := sep_swap hs
  have tAB := top_of_sep hs
  have o1 : order A B < θ₁ := (hs1 _ hd1).2
  have o2 : order A B < θ₂ := by rw [order_symm]; exact (hs2 _ hd2).2
  have hsw := lam_swap hlam hs
  -- a separation of λ-order below (A, B) has order below both θ's
  have small : ∀ X Y : G.Sub, IsSeparation X Y → lam (X, Y) < lam (A, B) →
      order X Y < θ₁ ∧ order X Y < θ₂ := by
    intro X Y hXY hl
    have := ord_le hlam hXY hs hl
    exact ⟨lt_of_le_of_lt this o1, lt_of_le_of_lt this o2⟩
  refine ⟨?_, ?_⟩
  · -- (A, B) is robust
    intro C D hCD hdisj
    by_contra hn
    push Not at hn
    obtain ⟨lC, lD⟩ := hn
    have hDC : D.union C = A := by rw [sub_eq_iff] at hCD ⊢; exact ⟨by rw [← hCD.1]; exact Set.union_comm _ _, by rw [← hCD.2]; exact Set.union_comm _ _⟩
    have sC := sep_piece hs hCD hdisj
    have sD := sep_piece hs hDC (by rw [Set.inter_comm]; exact hdisj)
    have hv := tAB.1
    have he := tAB.2
    rw [sub_eq_iff] at hCD
    change C.verts ∪ D.verts = A.verts ∧ C.edges ∪ D.edges = A.edges at hCD
    -- each piece lies on the 𝒯₂ side
    have key : ∀ X Y : G.Sub, IsSeparation X (B.union Y) → lam (X, B.union Y) < lam (A, B) →
        (X, B.union Y) ∈ 𝒯₂ := by
      intro X Y hX hl
      obtain ⟨so1, so2⟩ := small _ _ hX hl
      have in1 : (X, B.union Y) ∈ 𝒯₁ := by
        rcases ht1 _ _ hX so1 with h | h
        · exact h
        · exfalso
          refine cover3 h31 h hd1 hd1 (fun x => ?_) (fun x => ?_)
          · have : x ∈ A.verts ∪ B.verts := by rw [hv]; trivial
            rcases this with h' | h'
            · exact Or.inr (Or.inl h')
            · exact Or.inl (Or.inl h')
          · have : x ∈ A.edges ∪ B.edges := by rw [he]; trivial
            rcases this with h' | h'
            · exact Or.inr (Or.inl h')
            · exact Or.inl (Or.inl h')
      rcases ht2 _ _ hX (by rw [order_symm] at so2 ⊢; exact so2) with h | h
      · exact h
      · exact absurd (hmin _ _ hX ⟨in1, h⟩) (not_le.2 hl)
    have kC := key C D sC lC
    have kD := key D C sD lD
    refine cover3 h32 kC kD hd2 (fun x => ?_) (fun x => ?_)
    · have : x ∈ A.verts ∪ B.verts := by rw [hv]; trivial
      rw [← hCD.1] at this
      rcases this with (h' | h') | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
    · have : x ∈ A.edges ∪ B.edges := by rw [he]; trivial
      rw [← hCD.2] at this
      rcases this with (h' | h') | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  · -- (B, A) is robust
    intro C D hCD hdisj
    by_contra hn
    push Not at hn
    obtain ⟨lC, lD⟩ := hn
    rw [hsw] at lC lD
    have hDC : D.union C = B := by rw [sub_eq_iff] at hCD ⊢; exact ⟨by rw [← hCD.1]; exact Set.union_comm _ _, by rw [← hCD.2]; exact Set.union_comm _ _⟩
    have sC := sep_piece hBA hCD hdisj
    have sD := sep_piece hBA hDC (by rw [Set.inter_comm]; exact hdisj)
    have hv := tAB.1
    have he := tAB.2
    rw [sub_eq_iff] at hCD
    change C.verts ∪ D.verts = B.verts ∧ C.edges ∪ D.edges = B.edges at hCD
    have key : ∀ X Y : G.Sub, IsSeparation X (A.union Y) → lam (X, A.union Y) < lam (A, B) →
        (X, A.union Y) ∈ 𝒯₁ := by
      intro X Y hX hl
      obtain ⟨so1, so2⟩ := small _ _ hX hl
      have in2 : (X, A.union Y) ∈ 𝒯₂ := by
        rcases ht2 _ _ hX so2 with h | h
        · exact h
        · exfalso
          refine cover3 h32 h hd2 hd2 (fun x => ?_) (fun x => ?_)
          · have : x ∈ A.verts ∪ B.verts := by rw [hv]; trivial
            rcases this with h' | h'
            · exact Or.inl (Or.inl h')
            · exact Or.inr (Or.inl h')
          · have : x ∈ A.edges ∪ B.edges := by rw [he]; trivial
            rcases this with h' | h'
            · exact Or.inl (Or.inl h')
            · exact Or.inr (Or.inl h')
      rcases ht1 _ _ hX so1 with h | h
      · exact h
      · have := hmin _ _ (sep_swap hX) ⟨h, in2⟩
        rw [lam_swap hlam hX] at this
        exact absurd this (not_le.2 hl)
    have kC := key C D sC lC
    have kD := key D C sD lD
    refine cover3 h31 kC kD hd1 (fun x => ?_) (fun x => ?_)
    · have : x ∈ A.verts ∪ B.verts := by rw [hv]; trivial
      rw [← hCD.1] at this
      rcases this with h' | (h' | h')
      · exact Or.inr (Or.inr h')
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · have : x ∈ A.edges ∪ B.edges := by rw [he]; trivial
      rw [← hCD.2] at this
      rcases this with h' | (h' | h')
      · exact Or.inr (Or.inr h')
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')

end RobertsonSeymour1991.GM10.TangleTree

open RobertsonSeymour1991.GM10.TangleTree in
theorem solution {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E)
    (θ₁ θ₂ : ℕ) (𝒯₁ 𝒯₂ : Set (G.Sub × G.Sub))
    (h₁ : G.IsTangle θ₁ 𝒯₁) (h₂ : G.IsTangle θ₂ 𝒯₂) (hd : ¬ 𝒯₁ ⊆ 𝒯₂ ∧ ¬ 𝒯₂ ⊆ 𝒯₁)
    {Λ : Type} [LinearOrder Λ] (lam : G.Sub × G.Sub → Λ) (hlam : G.IsTieBreaker lam)
    (A B : G.Sub) (hAB : Hypergraph.IsDistinction lam 𝒯₁ 𝒯₂ A B) :
    Hypergraph.IsDoublyRobust lam A B :=
  main102 G θ₁ θ₂ 𝒯₁ 𝒯₂ h₁ h₂ lam hlam A B hAB

#print axioms solution
