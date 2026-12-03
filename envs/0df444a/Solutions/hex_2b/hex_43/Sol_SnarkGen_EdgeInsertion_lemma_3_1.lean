-- Prove2me | solution 1 for SnarkGen.EdgeInsertion.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-03T00:30:09.515738+00:00
-- url     : https://prove2.me/submissions/bfdfcf89-13e1-49aa-9f2a-aebbde89a176

import Definitions.hex_8c.hex_fa.Def_SnarkGen_EdgeInsertion_Colourable
import Definitions.hex_81.hex_35.Def_SnarkGen_EdgeInsertion_EvenTwoFactor

open SimpleGraph SnarkGen.EdgeInsertion
open scoped Sym2

private theorem cubic_colouring_even_factor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3)
    (C : G.lineGraph.Coloring (Fin 3)) : ∃ F : SimpleGraph V, IsEvenTwoFactor G F := by
  classical
  let colour (e : Sym2 V) : Fin 3 := if h : e ∈ G.edgeSet then C ⟨e, h⟩ else 2
  have colour_at (v : V) :
      Function.Bijective (fun w : G.neighborSet v => colour s(v, w.val)) := by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨?_, by rw [card_neighborSet_eq_degree, hG v]; simp⟩
    intro a b hab
    by_contra hne
    have ha : s(v, a.val) ∈ G.edgeSet := a.prop
    have hb : s(v, b.val) ∈ G.edgeSet := b.prop
    apply C.valid (v := ⟨_, ha⟩) (w := ⟨_, hb⟩) ?_ (by simpa [colour, ha, hb] using hab)
    apply lineGraph_adj_iff_exists.mpr
    refine ⟨?_, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    intro he
    apply hne
    apply Subtype.ext
    exact (Sym2.mkEmbedding v).injective (congrArg Subtype.val he)
  have unique (v : V) (i : Fin 3) : ∃! w, G.Adj v w ∧ colour s(v, w) = i := by
    obtain ⟨⟨w, hw⟩, hi⟩ := (colour_at v).surjective i
    refine ⟨w, ⟨hw, hi⟩, ?_⟩
    intro x hx
    have e : (⟨x, hx.1⟩ : G.neighborSet v) = ⟨w, hw⟩ :=
      (colour_at v).injective (hx.2.trans hi.symm)
    exact congrArg Subtype.val e
  let F : SimpleGraph V := fromEdgeSet {e ∈ G.edgeSet | colour e ≠ 2}
  let M : SimpleGraph V := fromEdgeSet {e ∈ G.edgeSet | colour e = 0}
  letI : DecidableRel F.Adj := fun _ _ => Classical.propDecidable _
  have fAdj (v w : V) : F.Adj v w ↔ G.Adj v w ∧ colour s(v, w) ≠ 2 := by
    exact ⟨fun h => h.1, fun h => ⟨h, h.1.ne⟩⟩
  have mAdj (v w : V) : M.Adj v w ↔ G.Adj v w ∧ colour s(v, w) = 0 := by
    exact ⟨fun h => h.1, fun h => ⟨h, h.1.ne⟩⟩
  have hF : F.IsRegularOfDegree 2 := by
    intro v
    obtain ⟨a, ha, ua⟩ := unique v 0
    obtain ⟨b, hb, ub⟩ := unique v 1
    have hne : a ≠ b := by
      intro h
      subst b
      have : (0 : Fin 3) = 1 := ha.2.symm.trans hb.2
      omega
    have heq : F.neighborFinset v = {a, b} := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, fAdj]
      constructor
      · intro hw
        have hc : colour s(v, w) = 0 ∨ colour s(v, w) = 1 := by omega
        exact hc.imp (fun h => ua _ ⟨hw.1, h⟩) (fun h => ub _ ⟨hw.1, h⟩)
      · rintro (rfl | rfl)
        · exact ⟨ha.1, by rw [ha.2]; decide⟩
        · exact ⟨hb.1, by rw [hb.2]; decide⟩
    rw [← card_neighborFinset_eq_degree, heq, Finset.card_pair_eq_two_iff.mpr hne]
  have hMF : M ≤ F := by
    intro v w h
    obtain ⟨hg, hc⟩ := (mAdj v w).mp h
    exact (fAdj v w).mpr ⟨hg, by rw [hc]; decide⟩
  have hM : (F.toSubgraph M hMF).IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    change ∃! w, M.Adj v w
    simpa only [mAdj] using unique v 0
  refine ⟨F, ⟨fun v w h => ((fAdj v w).mp h).1, hF⟩, ?_⟩
  intro c
  rw [Nat.card_eq_fintype_card]
  exact ConnectedComponent.even_card_of_isPerfectMatching c hM

private theorem even_cycle_pairing {V : Type*} {F : SimpleGraph V} {a : V}
    (p : F.Walk a a) (hp : p.IsCycle) (c : F.ConnectedComponent)
    (hs : p.toSubgraph.verts = c.supp) (he : Even (Nat.card c.supp)) :
    ∃ f : c.supp → c.supp, Function.Involutive f ∧ ∀ v : c.supp, F.Adj v.val (f v).val := by
  classical
  let idx (i : Fin p.length) : c.supp :=
    ⟨p.getVert i.val, by rw [← hs, Walk.mem_verts_toSubgraph]; exact p.getVert_mem_support _⟩
  have hi : Function.Injective idx := by
    intro i j hij
    apply Fin.ext
    exact hp.getVert_injOn' (by have := i.isLt; change i.val ≤ p.length - 1; omega)
      (by have := j.isLt; change j.val ≤ p.length - 1; omega) (congrArg Subtype.val hij)
  have hn : 0 < p.length := by have := hp.three_le_length; omega
  have hj : Function.Surjective idx := by
    intro x
    have hx : x.val ∈ p.toSubgraph.verts := by simpa only [hs] using x.prop
    rw [Walk.mem_verts_toSubgraph] at hx
    obtain ⟨n, hnval, hnle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases hlt : n < p.length
    · exact ⟨⟨n, hlt⟩, Subtype.ext hnval⟩
    · have hlast : n = p.length := by omega
      refine ⟨⟨0, hn⟩, Subtype.ext ?_⟩
      simpa [idx, hlast] using hnval
  let e : Fin p.length ≃ c.supp := Equiv.ofBijective idx ⟨hi, hj⟩
  have hlen : Even p.length := by
    rwa [← Nat.card_fin p.length, Nat.card_congr e]
  obtain ⟨k, hk⟩ := hlen
  let flip (i : Fin p.length) : Fin p.length :=
    if h : i.val % 2 = 0 then ⟨i.val + 1, by have := i.isLt; omega⟩
    else ⟨i.val - 1, by have := i.isLt; omega⟩
  have hf : Function.Involutive flip := by
    intro i
    apply Fin.ext
    by_cases h : i.val % 2 = 0
    · have ho : (i.val + 1) % 2 ≠ 0 := by omega
      simp [flip, h, ho]
    · have ho : (i.val - 1) % 2 = 0 := by omega
      simp [flip, h, ho]
      have := i.isLt
      omega
  have ha (i : Fin p.length) : F.Adj (e i).val (e (flip i)).val := by
    change F.Adj (p.getVert i.val) (p.getVert (flip i).val)
    by_cases h : i.val % 2 = 0
    · simpa [flip, h] using p.adj_getVert_succ i.isLt
    · have hpos : 0 < i.val := by omega
      have hb : i.val - 1 < p.length := by have := i.isLt; omega
      simpa [flip, h, Nat.sub_add_cancel hpos] using (p.adj_getVert_succ hb).symm
  refine ⟨fun v => e (flip (e.symm v)), ?_, ?_⟩
  · intro v
    simp [hf (e.symm v)]
  · intro v
    simpa using ha (e.symm v)

private theorem even_factor_pairing {V : Type*} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} (hF : IsEvenTwoFactor G F) :
    ∃ mate : V → V, Function.Involutive mate ∧ ∀ v, F.Adj v (mate v) := by
  classical
  have hreg : F.IsRegularOfDegree 2 := hF.1.2
  have hcycles : F.IsCycles := by
    intro v _
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, card_neighborSet_eq_degree, hreg v]
  have comp (c : F.ConnectedComponent) :
      ∃ f : c.supp → c.supp, Function.Involutive f ∧ ∀ v : c.supp, F.Adj v.val (f v).val := by
    obtain ⟨a, ha⟩ := c.nonempty_supp
    have hn : (F.neighborSet a).Nonempty := degree_pos_iff_nonempty.mp (by rw [hreg a]; decide)
    obtain ⟨p, hp, hs⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp ha hn
    exact even_cycle_pairing p hp c hs (hF.2 c)
  choose pair hpair hAdj using comp
  let mate (v : V) := (pair (F.connectedComponentMk v) ⟨v, rfl⟩).val
  have hm (c : F.ConnectedComponent) (v : c.supp) : mate v.val = (pair c v).val := by
    obtain ⟨v, hv⟩ := v
    change F.connectedComponentMk v = c at hv
    subst c
    rfl
  refine ⟨mate, ?_, ?_⟩
  · intro v
    let c := F.connectedComponentMk v
    let x : c.supp := ⟨v, rfl⟩
    change mate (mate x.val) = x.val
    rw [hm c x, hm c (pair c x), hpair c x]
  · intro v
    exact hAdj (F.connectedComponentMk v) ⟨v, rfl⟩

private theorem unique_adj_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {A B : SimpleGraph V} (hBA : B ≤ A) (v : V)
    [Fintype (A.neighborSet v)] [Fintype (B.neighborSet v)]
    (hdeg : A.degree v = B.degree v + 1) :
    ∃! w, A.Adj v w ∧ ¬ B.Adj v w := by
  classical
  change ∃! w, (A \ B).Adj v w
  apply degree_eq_one_iff_existsUnique_adj.mp
  rw [← card_neighborFinset_eq_degree, neighborFinset_sdiff, Finset.card_sdiff_of_subset,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hdeg]
  · omega
  · intro w hw
    exact (A.mem_neighborFinset v w).mpr (hBA ((B.mem_neighborFinset v w).mp hw))

private theorem even_factor_cubic_colouring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3)
    (F : SimpleGraph V) (hF : IsEvenTwoFactor G F) : Colourable G := by
  classical
  obtain ⟨mate, hm, ha⟩ := even_factor_pairing hF
  let M : SimpleGraph V :=
    { Adj := fun v w => mate v = w
      symm := ⟨fun v w h => by rw [← h, hm v]⟩
      loopless := ⟨fun v h => (ha v).ne h.symm⟩ }
  have hM : M.IsRegularOfDegree 1 := by
    intro v
    apply degree_eq_one_iff_existsUnique_adj.mpr
    exact ⟨mate v, rfl, fun _ h => Eq.symm h⟩
  have hMF : M ≤ F := by
    intro v w h
    change mate v = w at h
    exact h ▸ ha v
  have hFG : F ≤ G := hF.1.1
  have hFdeg : F.IsRegularOfDegree 2 := hF.1.2
  have mid (v : V) := unique_adj_sdiff hMF v (by rw [hM v, hFdeg v])
  have outer (v : V) := unique_adj_sdiff hFG v (by rw [hFdeg v, hG v])
  let colour (e : G.edgeSet) : Fin 3 :=
    if e.val ∈ M.edgeSet then 0 else if e.val ∈ F.edgeSet then 1 else 2
  refine ⟨Coloring.mk colour ?_⟩
  intro a b hab hc
  obtain ⟨hne, v, hva, hvb⟩ := lineGraph_adj_iff_exists.mp hab
  obtain ⟨x, hx⟩ := Sym2.mem_iff_exists.mp hva
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hvb
  apply hne
  have hgx : G.Adj v x := by simpa only [← mem_edgeSet, ← hx] using a.prop
  have hgy : G.Adj v y := by simpa only [← mem_edgeSet, ← hy] using b.prop
  suffices hxy : x = y by
    subst y
    exact Subtype.ext (hx.trans hy.symm)
  simp only [colour, hx, hy, mem_edgeSet] at hc
  by_cases mx : M.Adj v x <;> by_cases my : M.Adj v y <;>
    by_cases fx : F.Adj v x <;> by_cases fy : F.Adj v y <;>
    simp [mx, my, fx, fy] at hc
  all_goals
    first
    | exact (show mate v = x from mx).symm.trans (show mate v = y from my)
    | obtain ⟨z, _, hz⟩ := mid v
      exact (hz x ⟨fx, mx⟩).trans (hz y ⟨fy, my⟩).symm
    | obtain ⟨z, _, hz⟩ := outer v
      exact (hz x ⟨hgx, fx⟩).trans (hz y ⟨hgy, fy⟩).symm
    | exfalso
      omega

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) :
    Colourable G ↔ ∃ F : SimpleGraph V, IsEvenTwoFactor G F := by
  constructor
  · rintro ⟨C⟩
    exact cubic_colouring_even_factor G hG C
  · rintro ⟨F, hF⟩
    exact even_factor_cubic_colouring G hG F hF
