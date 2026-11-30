-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:51:54.516037+00:00
-- url     : https://prove2.me/submissions/394ec9d3-2fbe-4b9f-a80c-d990dca344b8

import Definitions.hex_37.hex_82.Def_WeightedThreeSetPacking_Main_Analysis

open WeightedThreeSetPacking.Main

namespace L42Aux

open Classical

/-- Two distinct paths with the same endpoints yield a cycle of length at most
the sum of their lengths. -/
theorem egirth_le_of_two_paths {V : Type} {G : SimpleGraph V} {x y : V}
    (p q : G.Walk x y) (hp : p.IsPath) (hq : q.IsPath) (hne : p ≠ q) :
    G.egirth ≤ ((p.length + q.length : ℕ) : ℕ∞) := by
  let s : Set (Sym2 V) := {e | e ∈ p.edges ∨ e ∈ q.edges}
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet s
  have hHG : H ≤ G := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with h | h
    · exact p.adj_of_mem_edges h
    · exact q.adj_of_mem_edges h
  have hpH : ∀ e, e ∈ p.edges → e ∈ H.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Or.inl he, G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)⟩
  have hqH : ∀ e, e ∈ q.edges → e ∈ H.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Or.inr he, G.not_isDiag_of_mem_edgeSet (q.edges_subset_edgeSet he)⟩
  have hnotacyc : ¬ H.IsAcyclic := by
    intro hac
    have := SimpleGraph.IsAcyclic.path_unique hac ⟨p.transfer H hpH, hp.transfer hpH⟩ ⟨q.transfer H hqH, hq.transfer hqH⟩
    have h2 : p.transfer H hpH = q.transfer H hqH := congrArg Subtype.val this
    apply hne
    have h3 := congrArg (fun w => w.transfer G (fun e he =>
      SimpleGraph.edgeSet_mono hHG (w.edges_subset_edgeSet he))) h2
    simpa [SimpleGraph.Walk.transfer_transfer, SimpleGraph.Walk.transfer_self] using h3
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hnotacyc
  obtain ⟨a, c, hc⟩ := hnotacyc
  have hcG := hc.mapLe hHG
  refine le_trans (SimpleGraph.egirth_le_length hcG) ?_
  have hlen : (c.mapLe hHG).length = c.length := by simp
  rw [hlen]
  have hnd : c.edges.Nodup := hc.edges_nodup
  have hsub : c.edges.toFinset ⊆ p.edges.toFinset ∪ q.edges.toFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    have := c.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at this
    rcases this.1 with h | h
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr h)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h)
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at h1
  have h2 := Finset.card_union_le p.edges.toFinset q.edges.toFinset
  have h3 := List.toFinset_card_le p.edges
  have h4 := List.toFinset_card_le q.edges
  rw [SimpleGraph.Walk.length_edges] at h1 h3 h4
  exact_mod_cast (by omega : c.length ≤ p.length + q.length)


variable {V : Type} [Fintype V] [DecidableEq V]

theorem arc_facts (D : Analysis V) (hvalid : ValidAnalysis D) {e : V × V × V}
    (he : e ∈ arcs D) :
    e.1 ∉ D.A ∧ D.graph.Adj e.1 e.2.1 ∧ D.graph.Adj e.1 e.2.2 ∧ e.2.1 ∈ D.A ∧
      e.2.2 ∈ D.A ∧ e.2.1 ≠ e.2.2 ∧ D.center e.1 = e.2.2 := by
  obtain ⟨_, hindA, _, _, _, hcenter⟩ := hvalid
  obtain ⟨o, u, v⟩ := e
  simp only [arcs, claw, neighbors, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, Finset.mem_singleton, exists_eq_left] at he
  obtain ⟨hvA, ⟨hoO, hcv⟩, ⟨huA, huv⟩, hou⟩ := he
  have hc := hcenter o hoO
  simp only [neighbors, Finset.mem_filter, Finset.mem_singleton, exists_eq_left] at hc
  obtain ⟨⟨hcA, hco⟩, _⟩ := hc
  rw [hcv] at hcA hco
  have hoA : o ∉ D.A := by
    intro hoA
    rcases hou with h | h
    · subst h
      rcases hco with h' | h'
      · exact huv h'.symm
      · exact hindA u hoA v hvA (fun h'' => huv h'') h'
    · exact hindA o hoA u huA (D.graph.ne_of_adj h) h
  refine ⟨hoA, ?_, ?_, huA, hvA, huv, hcv⟩
  · rcases hou with h | h
    · exact absurd (h ▸ huA) hoA
    · exact h
  · rcases hco with h | h
    · exact absurd (h ▸ hvA) hoA
    · exact h

theorem linked_symm (D : Analysis V) (i : ℕ) (I : Finset V) {x y : V}
    (h : linked D i I x y) : linked D i I y x := by
  obtain ⟨hx, hy, e, he, hl, h⟩ := h
  exact ⟨hy, hx, e, he, hl, h.symm⟩

/-- The (undirected, loopless) graph of linked pairs. -/
def linkGraph (D : Analysis V) (i : ℕ) (I : Finset V) : SimpleGraph V :=
  SimpleGraph.fromRel (linked D i I)

theorem reachable_of_rtg (D : Analysis V) (i : ℕ) (I : Finset V) {x y : V}
    (h : Relation.ReflTransGen (linked D i I) x y) : (linkGraph D i I).Reachable x y := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail b c _ hbc ih =>
    by_cases hb : b = c
    · subst hb; exact ih
    · exact ih.trans (SimpleGraph.Adj.reachable (by
        rw [linkGraph, SimpleGraph.fromRel_adj]; exact ⟨hb, Or.inl hbc⟩))

theorem rtg_symm (D : Analysis V) (i : ℕ) (I : Finset V) {x y : V}
    (h : Relation.ReflTransGen (linked D i I) x y) : Relation.ReflTransGen (linked D i I) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih => exact Relation.ReflTransGen.head (linked_symm D i I hbc) ih

theorem support_sub_component (D : Analysis V) (i : ℕ) (I : Finset V) (v₀ : V) :
    ∀ {x y : V} (w : (linkGraph D i I).Walk x y), x ∈ component D i I v₀ →
      ∀ z ∈ w.support, z ∈ component D i I v₀ := by
  intro x y w
  induction w with
  | nil => intro hx z hz; simp at hz; subst hz; exact hx
  | cons h p ih =>
    intro hx z hz
    rename_i a b c
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with hz | hz
    · subst hz; exact hx
    · apply ih _ z hz
      rw [linkGraph, SimpleGraph.fromRel_adj] at h
      have hl : linked D i I a b := h.2.elim id (linked_symm D i I)
      simp only [component, Finset.mem_filter] at hx ⊢
      exact ⟨hl.2.1, hx.2.tail hl⟩

theorem lift_walk (D : Analysis V) (hvalid : ValidAnalysis D) (I : Finset V) :
    ∀ {x y : V} (w : (linkGraph D 3 I).Walk x y), ∃ W : D.graph.Walk x y,
      W.length = 2 * w.length ∧ ∀ ed ∈ W.edges, ∃ e ∈ arcs D, arcLayer D e ≤ 3 ∧
        ∃ z, (z = e.2.1 ∨ z = e.2.2) ∧ ed = s(e.1, z) := by
  intro x y w
  induction w with
  | nil => exact ⟨SimpleGraph.Walk.nil, by simp, by simp⟩
  | cons h p ih =>
    rename_i a b c
    obtain ⟨W, hWl, hWe⟩ := ih
    rw [linkGraph, SimpleGraph.fromRel_adj] at h
    have hl : linked D 3 I a b := h.2.elim id (linked_symm D 3 I)
    obtain ⟨_, _, e, he, hlay, hor⟩ := hl
    obtain ⟨_, h1, h2, _, _, _, _⟩ := arc_facts D hvalid he
    have hxa : a = e.2.1 ∨ a = e.2.2 := by rcases hor with h | h <;> [exact Or.inl h.1.symm; exact Or.inr h.2.symm]
    have hxb : b = e.2.1 ∨ b = e.2.2 := by rcases hor with h | h <;> [exact Or.inr h.2.symm; exact Or.inl h.1.symm]
    have hadj : ∀ z, (z = e.2.1 ∨ z = e.2.2) → D.graph.Adj e.1 z := by
      rintro z (rfl | rfl) <;> assumption
    refine ⟨SimpleGraph.Walk.cons ((hadj a hxa).symm) (SimpleGraph.Walk.cons (hadj b hxb) W),
      by simp [hWl]; ring, ?_⟩
    intro ed hed
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hed
    rcases hed with hed | hed | hed
    · exact ⟨e, he, hlay, a, hxa, hed.trans (Sym2.eq_swap)⟩
    · exact ⟨e, he, hlay, b, hxb, hed⟩
    · exact hWe ed hed

end L42Aux

open L42Aux in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D)
    (hparameters : FixedParameters D) (hgirth : FinalHighGirth D)
    (T : Finset V) (hfinal : FinalComponent D T) :
    internalArcs D T 4 = internalArcs D T 3 ∧
    ∀ e ∈ internalArcs D T 4, a^2 * D.w e.2.2 < D.w e.2.1 := by
  classical
  obtain ⟨hcut, hthr⟩ := hparameters
  obtain ⟨v₀, hv₀, rfl⟩ := hfinal
  -- size bound
  have hR3 : remaining D 3 = (remaining D 2).filter (fun v =>
      (component D 3 (remaining D 2) v).card < D.cutoff ∧
      (2 = 0 ∨ component D 3 (remaining D 2) v = component D 3 D.A v)) := rfl
  have hcard : (component D 3 (remaining D 3) v₀).card ≤ 6 := by
    have h1 := hv₀
    rw [hR3, Finset.mem_filter] at h1
    have hsub : component D 3 (remaining D 3) v₀ ⊆ component D 3 (remaining D 2) v₀ := by
      intro z hz
      simp only [component, Finset.mem_filter] at hz ⊢
      have hIsub : (remaining D 3) ⊆ remaining D 2 := by rw [hR3]; exact Finset.filter_subset _ _
      refine ⟨hIsub hz.1, Relation.ReflTransGen.mono ?_ _ _ hz.2⟩
      intro x y ⟨hx, hy, rest⟩
      exact ⟨hIsub hx, hIsub hy, rest⟩
    have := Finset.card_le_card hsub
    omega
  -- key: every internal arc has layer ≤ 3
  have key : ∀ e ∈ arcs D, e.2.1 ∈ component D 3 (remaining D 3) v₀ → e.2.2 ∈ component D 3 (remaining D 3) v₀ →
      arcLayer D e ≤ 3 := by
    intro e he hu hv
    by_contra hlay
    obtain ⟨hoA, hou, hov, huA, hvA, huv, hcv⟩ := arc_facts D hvalid he
    have rtg : Relation.ReflTransGen (linked D 3 (remaining D 3)) e.2.2 e.2.1 := by
      simp only [component, Finset.mem_filter] at hu hv
      exact (rtg_symm D 3 _ hv.2).trans hu.2
    obtain ⟨γ, hγ⟩ := (reachable_of_rtg D 3 (remaining D 3) rtg).exists_isPath
    have hγlen : γ.length ≤ 5 := by
      have hsup := support_sub_component D 3 (remaining D 3) v₀ γ hv
      have hnd := hγ.support_nodup
      have hsub : γ.support.toFinset ⊆ component D 3 (remaining D 3) v₀ := by
        intro z hz; exact hsup z (List.mem_toFinset.mp hz)
      have h1 := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd, SimpleGraph.Walk.length_support] at h1
      omega
    obtain ⟨W, hWl, hWe⟩ := lift_walk D hvalid (remaining D 3) γ
    let P := W.bypass
    have hP : P.IsPath := W.bypass_isPath
    have hPl : P.length ≤ 10 := by
      have := W.length_bypass_le_length; show W.bypass.length ≤ 10; omega
    let Q : D.graph.Walk e.2.2 e.2.1 :=
      SimpleGraph.Walk.cons hov.symm (SimpleGraph.Walk.cons hou SimpleGraph.Walk.nil)
    have hQ : Q.IsPath := by
      have hvo : e.2.2 ≠ e.1 := fun h => hoA (h ▸ hvA)
      have huo : e.2.1 ≠ e.1 := fun h => hoA (h ▸ huA)
      simp only [Q, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.isPath_iff_eq_nil,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, true_and]
      exact ⟨fun h => huo h.symm, fun h => h.elim (fun h => hvo h) (fun h => huv h.symm)⟩
    by_cases hPQ : P = Q
    · -- the edge {o, u} comes from a layer ≤ 3 arc, which must be e itself
      have hed : s(e.1, e.2.1) ∈ W.edges := by
        apply W.edges_bypass_subset_edges
        change s(e.1, e.2.1) ∈ P.edges
        rw [hPQ]; simp [Q]
      obtain ⟨e', he', hlay', z, hz, hzeq⟩ := hWe _ hed
      obtain ⟨hoA', _, _, huA', hvA', huv', hcv'⟩ := arc_facts D hvalid he'
      rw [Sym2.eq_iff] at hzeq
      rcases hzeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hv' : e'.2.2 = e.2.2 := by rw [← hcv', ← h1, hcv]
        have hu' : e'.2.1 = e.2.1 := by
          rcases hz with hz | hz
          · rw [← hz, h2]
          · exact absurd (h2.trans (hz.trans hv')) huv
        have : e' = e := Prod.ext h1.symm (Prod.ext hu' hv')
        exact hlay (this ▸ hlay')
      · exact hoA (h1 ▸ (by rcases hz with hz | hz <;> rw [hz] <;> assumption))
    · have hg := egirth_le_of_two_paths P Q hP hQ hPQ
      have hQl : Q.length = 2 := rfl
      unfold FinalHighGirth at hgirth
      rw [hcut] at hgirth
      have : ((P.length + Q.length : ℕ) : ℕ∞) ≤ ((2 * (7 - 1) : ℕ) : ℕ∞) := by
        exact_mod_cast (by omega : P.length + Q.length ≤ 2 * (7 - 1))
      exact absurd (lt_of_lt_of_le hgirth (hg.trans this)) (lt_irrefl _)
  have hlay3 : ∀ e ∈ internalArcs D (component D 3 (remaining D 3) v₀) 4, arcLayer D e ≤ 3 := by
    intro e he
    simp only [internalArcs, Finset.mem_filter] at he
    exact key e he.1 he.2.1 he.2.2.1
  refine ⟨?_, ?_⟩
  · ext e
    constructor
    · intro he
      have h3 := hlay3 e he
      simp only [internalArcs, Finset.mem_filter] at he ⊢
      exact ⟨he.1, he.2.1, he.2.2.1, h3⟩
    · intro he
      simp only [internalArcs, Finset.mem_filter] at he ⊢
      exact ⟨he.1, he.2.1, he.2.2.1, by omega⟩
  · intro e he
    have h3 := hlay3 e he
    simp only [internalArcs, Finset.mem_filter] at he
    obtain ⟨_, _, _, _, hvA, _, _⟩ := arc_facts D hvalid he.1
    have hwv : 0 < D.w e.2.2 := hvalid.1 _ (Finset.mem_union_left _ hvA)
    have ha0 : (0:ℝ) < a := by unfold a; norm_num
    have ha1 : a < 1 := by unfold a; norm_num
    have hk1 : D.threshold 1 = Real.sqrt a := by rw [hthr 1 (by norm_num)]; rfl
    have hk2 : D.threshold 2 = a := by rw [hthr 2 (by norm_num)]; rfl
    have hk3 : D.threshold 3 = a ^ 2 := by rw [hthr 3 (by norm_num)]; rfl
    have hsq : a ≤ Real.sqrt a := by
      rw [Real.le_sqrt ha0.le ha0.le]; nlinarith
    have ha2 : a ^ 2 ≤ a := by nlinarith
    have hratio : a ^ 2 < D.w e.2.1 / D.w e.2.2 := by
      unfold arcLayer at h3
      rw [hk1, hk2, hk3] at h3
      split_ifs at h3 with c1 c2 c3
      · linarith
      · linarith
      · exact c3
      · omega
    rwa [lt_div_iff₀ hwv] at hratio
