-- Prove2me | solution 1 for SmallClassesNeighbourhood.Linear.bounded_degree_spanning_tree
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T11:24:31.692484+00:00
-- url     : https://prove2.me/submissions/7b59f313-3451-4549-b57e-b708c1cba507

import Definitions.hex_d5.hex_88.Def_SmallClassesNeighbourhood_Linear_graphBasics
set_option autoImplicit false

namespace SCNSpan
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)

def kids (S : Finset V) (r : V) (par : V → V) (w : V) : Finset V :=
  S.filter (fun v => v ≠ r ∧ par v = w)

def tdeg (S : Finset V) (r : V) (par : V → V) (w : V) : ℕ :=
  (kids S r par w).card + (if w = r then 0 else 1)

def nb (S : Finset V) (r : V) (par : V → V) (w : V) : Finset V :=
  kids S r par w ∪ (if w = r then ∅ else {par w})

def Valid (S : Finset V) (r : V) (par : V → V) (rk : V → ℕ) : Prop :=
  r ∈ S ∧ (∀ v ∈ S, v ≠ r → par v ∈ S ∧ G.Adj v (par v) ∧ rk (par v) < rk v) ∧
  ∀ w ∈ S, tdeg S r par w ≤ d

variable {G d}

theorem mem_nb {S : Finset V} {r : V} {par : V → V} {w v : V} :
    v ∈ nb S r par w ↔ (v ∈ S ∧ v ≠ r ∧ par v = w) ∨ (w ≠ r ∧ v = par w) := by
  unfold nb kids
  split_ifs with h
  · simp [h]
  · simp [h, or_comm]

theorem card_nb {S : Finset V} {r : V} {par : V → V} {rk : V → ℕ}
    (hV : Valid G d S r par rk) {w : V} (hw : w ∈ S) :
    (nb S r par w).card = tdeg S r par w := by
  unfold nb tdeg
  split_ifs with h
  · simp
  · rw [card_union_of_disjoint, card_singleton]
    rw [disjoint_singleton_right]
    intro hm
    simp only [kids, mem_filter] at hm
    obtain ⟨hpS, hpr, hpp⟩ := hm
    have h1 := (hV.2.1 w hw h).2.2
    have h2 := (hV.2.1 (par w) hpS hpr).2.2
    rw [hpp] at h2
    omega

theorem nb_sub {S : Finset V} {r : V} {par : V → V} {rk : V → ℕ}
    (hV : Valid G d S r par rk) {w : V} (hw : w ∈ S) {v : V} (hv : v ∈ nb S r par w) :
    v ∈ S ∧ G.Adj w v := by
  rcases mem_nb.1 hv with ⟨hvS, hvr, hp⟩ | ⟨hwr, rfl⟩
  · refine ⟨hvS, ?_⟩
    have := (hV.2.1 v hvS hvr).2.1
    rw [hp] at this
    exact this.symm
  · exact ⟨(hV.2.1 w hw hwr).1, (hV.2.1 w hw hwr).2.1⟩

theorem extend {S : Finset V} {r : V} {par : V → V} {rk : V → ℕ}
    (hV : Valid G d S r par rk) (w u : V) (hw : w ∈ S) (hlt : tdeg S r par w < d)
    (hu : u ∉ S) (hadj : G.Adj w u) :
    Valid G d (insert u S) r (Function.update par u w) (Function.update rk u (rk w + 1)) := by
  have hwu : w ≠ u := fun h => hu (h ▸ hw)
  have hru : r ≠ u := fun h => hu (h ▸ hV.1)
  refine ⟨mem_insert_of_mem hV.1, ?_, ?_⟩
  · intro v hv hvr
    rcases mem_insert.1 hv with hvu | hvS
    · subst hvu
      rw [Function.update_self, Function.update_self, Function.update_of_ne hwu]
      exact ⟨mem_insert_of_mem hw, hadj.symm, by omega⟩
    · have hvu : v ≠ u := fun h => hu (h ▸ hvS)
      obtain ⟨h1, h2, h3⟩ := hV.2.1 v hvS hvr
      have hpu : par v ≠ u := fun h => hu (h ▸ h1)
      rw [Function.update_of_ne hvu, Function.update_of_ne hpu, Function.update_of_ne hvu]
      exact ⟨mem_insert_of_mem h1, h2, h3⟩
  · intro x hx
    have hc : filter (fun v => v ≠ r ∧ Function.update par u w v = x) S =
        filter (fun v => v ≠ r ∧ par v = x) S := by
      apply filter_congr
      intro v hv
      rw [Function.update_of_ne (fun h : v = u => hu (h ▸ hv))]
    have key : kids (insert u S) r (Function.update par u w) x =
        if x = w then insert u (kids S r par x) else kids S r par x := by
      unfold kids
      rw [filter_insert, hc, Function.update_self]
      by_cases hxw : x = w
      · subst hxw
        rw [if_pos ⟨hru.symm, rfl⟩, if_pos rfl]
      · rw [if_neg (fun h => hxw h.2.symm), if_neg hxw]
    have hnot : u ∉ kids S r par x := fun h => hu (mem_filter.1 h).1
    unfold tdeg
    rw [key]
    rcases mem_insert.1 hx with hxu | hxS
    · subst hxu
      rw [if_neg (Ne.symm hwu), if_neg (Ne.symm hru)]
      have : kids S r par x = ∅ := by
        apply eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨hvS, hvr, hp⟩ := mem_filter.1 hv
        exact hu (hp ▸ (hV.2.1 v hvS hvr).1)
      rw [this, card_empty]
      omega
    · have := hV.2.2 x hxS
      unfold tdeg at this hlt
      by_cases hxw : x = w
      · subst hxw
        rw [if_pos rfl, card_insert_of_notMem hnot]
        omega
      · rw [if_neg hxw]
        exact this

theorem main [Nonempty V] (G : SimpleGraph V) (d : ℕ)
    (hdegree : ∀ v : V, d ≤ Nat.card (G.neighborSet v)) :
    ∃ S : Finset V, S.Nonempty ∧
      (∀ v : (↑S : Set V), d ≤ Nat.card ((G.induce (↑S : Set V)).neighborSet v)) ∧
      ∃ T : SimpleGraph (↑S : Set V), T ≤ G.induce (↑S : Set V) ∧ T.IsTree ∧
        ∀ v, Nat.card (T.neighborSet v) ≤ d := by
  classical
  obtain ⟨v0⟩ := ‹Nonempty V›
  let P := (univ : Finset (Finset V)).filter (fun S => ∃ r par rk, Valid G d S r par rk)
  have hP : ({v0} : Finset V) ∈ P := by
    simp only [P, mem_filter, mem_univ, true_and]
    refine ⟨v0, id, fun _ => 0, mem_singleton_self _, ?_, ?_⟩
    · intro v hv hvr
      exact absurd (mem_singleton.1 hv) hvr
    · intro w hw
      rw [mem_singleton.1 hw]
      unfold tdeg kids
      rw [if_pos rfl]
      have : filter (fun v => v ≠ v0 ∧ id v = v0) {v0} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨h1, h2, _⟩ := mem_filter.1 hv
        exact h2 (mem_singleton.1 h1)
      rw [this]
      simp
  obtain ⟨S, hSP, hmax⟩ := exists_max_image P card ⟨_, hP⟩
  obtain ⟨r, par, rk, hV⟩ := (mem_filter.1 hSP).2
  have hrS := hV.1
  have hfull : ∀ w ∈ S, tdeg S r par w < d → ∀ u, G.Adj w u → u ∈ S := by
    intro w hw hlt u hu
    by_contra hus
    have := hmax (insert u S) (mem_filter.2 ⟨mem_univ _, r, _, _, extend hV w u hw hlt hus hu⟩)
    rw [card_insert_of_notMem hus] at this
    omega
  let T : SimpleGraph (↑S : Set V) :=
    SimpleGraph.fromRel (fun x y : (↑S : Set V) => x.1 ≠ r ∧ par x.1 = y.1)
  have hpS : ∀ x : (↑S : Set V), x.1 ≠ r → par x.1 ∈ (↑S : Set V) := fun x hx =>
    mem_coe.2 (hV.2.1 x.1 x.2 hx).1
  refine ⟨S, ⟨r, hrS⟩, ?_, T, ?_, ?_, ?_⟩
  · intro x
    by_cases h : tdeg S r par x.1 < d
    · calc d ≤ Nat.card (G.neighborSet x.1) := hdegree _
        _ ≤ Nat.card ((G.induce (↑S : Set V)).neighborSet x) :=
          Nat.card_le_card_of_injective
            (fun y => ⟨⟨y.1, mem_coe.2 (hfull x.1 x.2 h y.1 y.2)⟩, y.2⟩)
            (by
              intro a b hab
              apply Subtype.ext
              have := congrArg (fun z : (G.induce (↑S : Set V)).neighborSet x => z.1.1) hab
              exact this)
    · have hd : d ≤ tdeg S r par x.1 := not_lt.1 h
      calc d ≤ tdeg S r par x.1 := hd
        _ = Nat.card (nb S r par x.1) := by rw [Nat.card_eq_finsetCard, card_nb hV x.2]
        _ ≤ Nat.card ((G.induce (↑S : Set V)).neighborSet x) :=
          Nat.card_le_card_of_injective
            (fun y => ⟨⟨y.1, mem_coe.2 (nb_sub hV x.2 y.2).1⟩, (nb_sub hV x.2 y.2).2⟩)
            (by
              intro a b hab
              apply Subtype.ext
              have := congrArg (fun z : (G.induce (↑S : Set V)).neighborSet x => z.1.1) hab
              exact this)
  · intro x y h
    rw [SimpleGraph.fromRel_adj] at h
    show G.Adj x.1 y.1
    rcases h.2 with ⟨hxr, hp⟩ | ⟨hyr, hp⟩
    · have := (hV.2.1 x.1 x.2 hxr).2.1
      rw [hp] at this
      exact this
    · have := (hV.2.1 y.1 y.2 hyr).2.1
      rw [hp] at this
      exact this.symm
  · rw [SimpleGraph.isTree_iff_connected_and_card]
    have hroot : ∀ n, ∀ x : (↑S : Set V), rk x.1 = n → T.Reachable x ⟨r, hrS⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x hx
        by_cases hxr : x.1 = r
        · have : x = ⟨r, hrS⟩ := Subtype.ext hxr
          rw [this]
        · have hlt := (hV.2.1 x.1 x.2 hxr).2.2
          have hadj : T.Adj x ⟨par x.1, hpS x hxr⟩ := by
            rw [SimpleGraph.fromRel_adj]
            refine ⟨?_, Or.inl ⟨hxr, rfl⟩⟩
            intro he
            have := congrArg (fun z : (↑S : Set V) => rk z.1) he
            simp only at this
            omega
          exact hadj.reachable.trans (ih _ (hx ▸ hlt) _ rfl)
    refine ⟨?_, ?_⟩
    · haveI : Nonempty (↑S : Set V) := ⟨⟨r, hrS⟩⟩
      exact ⟨fun a b => (hroot _ a rfl).trans (hroot _ b rfl).symm⟩
    · let f : {x : (↑S : Set V) // x.1 ≠ r} → T.edgeSet := fun x =>
        ⟨s(x.1, ⟨par x.1.1, hpS x.1 x.2⟩), by
          show T.Adj x.1 ⟨par x.1.1, hpS x.1 x.2⟩
          rw [SimpleGraph.fromRel_adj]
          refine ⟨?_, Or.inl ⟨x.2, rfl⟩⟩
          intro he
          have := congrArg (fun z : (↑S : Set V) => rk z.1) he
          have hlt := (hV.2.1 x.1.1 x.1.2 x.2).2.2
          simp only at this
          omega⟩
      have hf : Function.Bijective f := by
        constructor
        · intro x y hxy
          have h := congrArg Subtype.val hxy
          simp only [f, Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact Subtype.ext h1
          · exfalso
            have e1 := congrArg Subtype.val h1
            have e2 := congrArg Subtype.val h2
            simp only at e1 e2
            have l1 := (hV.2.1 x.1.1 x.1.2 x.2).2.2
            have l2 := (hV.2.1 y.1.1 y.1.2 y.2).2.2
            rw [e2] at l1
            rw [← e1] at l2
            omega
        · rintro ⟨e, he⟩
          induction e using Sym2.ind with
          | _ a b =>
            have h : T.Adj a b := he
            rw [SimpleGraph.fromRel_adj] at h
            rcases h.2 with ⟨har, hp⟩ | ⟨hbr, hp⟩
            · refine ⟨⟨a, har⟩, ?_⟩
              apply Subtype.ext
              show s(a, ⟨par a.1, _⟩) = s(a, b)
              congr 1
              exact Subtype.ext (by simpa using hp)
            · refine ⟨⟨b, hbr⟩, ?_⟩
              apply Subtype.ext
              show s(b, ⟨par b.1, _⟩) = s(a, b)
              rw [Sym2.eq_swap]
              congr 1
              exact Subtype.ext (by simpa using hp)
      rw [← Nat.card_congr (Equiv.ofBijective f hf)]
      have hS1 : 1 ≤ S.card := card_pos.2 ⟨r, hrS⟩
      have hcS : Nat.card (↑S : Set V) = S.card := Nat.card_eq_finsetCard S
      rw [hcS, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
      have h1 : Fintype.card {x : (↑S : Set V) // x.1 = r} = 1 :=
        Fintype.card_eq_one_iff.2 ⟨⟨⟨r, hrS⟩, rfl⟩, fun y => Subtype.ext (Subtype.ext y.2)⟩
      rw [h1, ← Nat.card_eq_fintype_card, hcS]
      omega
  · intro x
    calc Nat.card (T.neighborSet x) ≤ Nat.card (nb S r par x.1) :=
          Nat.card_le_card_of_injective
            (fun y => ⟨y.1.1, by
              have h : T.Adj x y.1 := y.2
              rw [SimpleGraph.fromRel_adj] at h
              rw [mem_nb]
              rcases h.2 with ⟨hxr, hp⟩ | ⟨hyr, hp⟩
              · exact Or.inr ⟨hxr, hp.symm⟩
              · exact Or.inl ⟨y.1.2, hyr, hp⟩⟩)
            (by
              intro a b hab
              apply Subtype.ext; apply Subtype.ext
              have := congrArg Subtype.val hab
              exact this)
      _ = tdeg S r par x.1 := by rw [Nat.card_eq_finsetCard, card_nb hV x.2]
      _ ≤ d := hV.2.2 x.1 x.2

end SCNSpan

open SmallClassesNeighbourhood.Linear in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) (d : ℕ)
    (hdegree : ∀ v : V, d ≤ Nat.card (G.neighborSet v)) :
    ∃ S : Finset V, S.Nonempty ∧
      (∀ v : (↑S : Set V), d ≤ Nat.card ((G.induce (↑S : Set V)).neighborSet v)) ∧
      ∃ T : SimpleGraph (↑S : Set V), T ≤ G.induce (↑S : Set V) ∧ T.IsTree ∧
        ∀ v, Nat.card (T.neighborSet v) ≤ d :=
  SCNSpan.main G d hdegree

#print axioms solution
