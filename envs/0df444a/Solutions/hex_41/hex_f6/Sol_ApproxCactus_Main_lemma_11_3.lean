-- Prove2me | solution 1 for ApproxCactus.Main.lemma_11_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:56:55.669842+00:00
-- url     : https://prove2.me/submissions/810cfd85-67a9-4ff0-bffb-3ba843820f8a

import Definitions.hex_53.hex_6c.Def_ApproxCactus_Main_Torso

open ApproxCactus.Main
set_option autoImplicit false

private theorem component_sides {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : Finset V × Finset V) (ht : IsSep G t)
    (K : Set V) (hK : IsComponentOf G (t.1 ∩ t.2) K) :
    (K ⊆ (t.1 : Set V) ∨ K ⊆ (t.2 : Set V)) ∧
      nbhd G K ⊆ (↑(t.1 ∩ t.2) : Set V) := by
  obtain ⟨c, rfl⟩ := hK
  let W := {v : V // v ∉ t.1 ∩ t.2}
  have cover (v : V) : v ∈ t.1 ∨ v ∈ t.2 := by
    have hv : v ∈ t.1 ∪ t.2 := by rw [ht.1]; exact Finset.mem_univ v
    exact Finset.mem_union.mp hv
  have same {x y : W} (hxy : (G.induce {v : V | v ∉ t.1 ∩ t.2}).Adj x y) :
      (x.1 ∈ t.1 ↔ y.1 ∈ t.1) := by
    have one {a b : W} (hab : G.Adj a.1 b.1) (ha : a.1 ∈ t.1) : b.1 ∈ t.1 := by
      by_contra hb
      have ha2 : a.1 ∉ t.2 := fun h => a.2 (Finset.mem_inter.mpr ⟨ha,h⟩)
      have hb2 : b.1 ∈ t.2 := (cover b.1).resolve_left hb
      exact ht.2 a.1 b.1 hab (Finset.mem_sdiff.mpr ⟨ha,ha2⟩)
        (Finset.mem_sdiff.mpr ⟨hb2,hb⟩)
    exact ⟨one hxy, one hxy.symm⟩
  have sameWalk {x y : W} (p : (G.induce {v : V | v ∉ t.1 ∩ t.2}).Walk x y) :
      (x.1 ∈ t.1 ↔ y.1 ∈ t.1) := by
    induction p with
    | nil => rfl
    | cons h p ih => exact (same h).trans ih
  constructor
  · obtain ⟨x,hx⟩ := c.nonempty_supp
    by_cases hxt : x.1 ∈ t.1
    · left
      rintro v ⟨y,hy,rfl⟩
      exact (sameWalk (c.reachable_of_mem_supp hx hy).some).mp hxt
    · right
      rintro v ⟨y,hy,rfl⟩
      apply (cover y.1).resolve_left
      intro hyt
      exact hxt ((sameWalk (c.reachable_of_mem_supp hx hy).some).mpr hyt)
  · rintro v ⟨hv, u, ⟨x,hx,rfl⟩, huv⟩
    by_contra hvsep
    let y : W := ⟨v,hvsep⟩
    have hy : y ∈ c.supp := c.mem_supp_of_adj_mem_supp hx huv
    exact hv ⟨y,hy,rfl⟩

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (q k β : ℕ)
    (hG : IsUnbreakableBelow G q k) (hβ : q < β) (s : Finset V × Finset V)
    (hs : IsIrrelevant G β k s) :
    (s.1 \ s.2).card ≤ q := by
  obtain ⟨hsk,t,ht,htk,htb,K,hK,hS1,hS2⟩ := hs
  have mem1 (v : V) : v ∈ s.1 ↔ v ∈ K ∨ v ∈ nbhd G K := by
    change v ∈ (↑s.1 : Set V) ↔ _
    rw [hS1]
    rfl
  have mem2 (v : V) : v ∈ s.2 ↔ v ∉ K := by
    change v ∈ (↑s.2 : Set V) ↔ _
    rw [hS2]
    rfl
  have hsep : IsSep G s := by
    constructor
    · ext v
      simp only [Finset.mem_union,Finset.mem_univ,iff_true]
      by_cases hv : v ∈ K
      · exact Or.inl ((mem1 v).mpr (Or.inl hv))
      · exact Or.inr ((mem2 v).mpr hv)
    · intro u v huv hu hv
      obtain ⟨hu1,hu2⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨hv2,hv1⟩ := Finset.mem_sdiff.mp hv
      have huK : u ∈ K := by
        by_contra h
        exact hu2 ((mem2 u).mpr h)
      have hvK : v ∉ K := (mem2 v).mp hv2
      exact hv1 ((mem1 v).mpr (Or.inr ⟨hvK,u,huK,huv⟩))
  have hsmall : min (s.1 \ s.2).card (s.2 \ s.1).card ≤ q := hG s hsep hsk
  have sides := component_sides G t ht K hK
  have hbig : β ≤ (s.2 \ s.1).card := by
    have toSide (A B : Finset V) (hKA : K ⊆ (A : Set V))
        (hNA : nbhd G K ⊆ (A : Set V)) : (B \ A) ⊆ (s.2 \ s.1) := by
      intro v hv
      obtain ⟨hvB,hvA⟩ := Finset.mem_sdiff.mp hv
      have hvK : v ∉ K := fun h => hvA (hKA h)
      refine Finset.mem_sdiff.mpr ⟨(mem2 v).mpr hvK, ?_⟩
      intro hv1
      rcases (mem1 v).mp hv1 with h | h
      · exact hvK h
      · exact hvA (hNA h)
    rcases sides.1 with hKA | hKB
    · have hNA : nbhd G K ⊆ (t.1 : Set V) := fun v hv => (Finset.mem_inter.mp (sides.2 hv)).1
      exact (le_min_iff.mp htb).2.trans (Finset.card_le_card (toSide t.1 t.2 hKA hNA))
    · have hNB : nbhd G K ⊆ (t.2 : Set V) := fun v hv => (Finset.mem_inter.mp (sides.2 hv)).2
      exact (le_min_iff.mp htb).1.trans (Finset.card_le_card (toSide t.2 t.1 hKB hNB))
  rcases min_le_iff.mp hsmall with h | h
  · exact h
  · exact False.elim (not_lt_of_ge h (hβ.trans_le hbig))
