-- Prove2me | solution 1 for CombOpt.SpanningTree.isSpanningTree_iff_card
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T12:32:24.213509+00:00
-- url     : https://prove2.me/submissions/a929a0d9-7197-4999-b440-f9f35ec21341

import Mathlib
import Definitions.hex_98.hex_d3.Def_CombOpt_SpanningTree_Graph_IsSpanningTree

/-!
Informal proof. Let `H` be the simple graph on `V` with `x ~ y` iff `x ≠ y` and some `e ∈ F` has
ends `{x, y}`. A walk of `G` inside `F` gives a walk of `H` (drop loops), so `H` is connected and
Mathlib gives `|V| ≤ |E(H)| + 1 ≤ |F| + 1`, as `E(H) ⊆ ends(F)`.
(→) If `F` is a forest, `F` has no loop and no two parallel edges (each would be a circuit), so
`ends` is injective on `F` and `E(H) = ends(F)` has `|F|` elements. A cycle `v, w, …, v` of `H`
lifts, choosing an edge of `F` for each step, to a circuit of `G` in `F`. So `H` is a tree and
`|F| + 1 = |V|`.
(←) If `F` contains a circuit `e₀ q` with `ends e₀ = {v, w}` and `q` a walk from `w` to `v`, then
`e₀ ∉ q`, and replacing every use of `e₀` in a walk by `q` or its reverse shows `F \ {e₀}` is
connected, so `|V| ≤ |F| − 1 + 1 = |F|`, contradicting `|F| = |V| − 1`.
-/

namespace SpanTreeCardAux

variable {V E : Type*} (G : CombOpt.SpanningTree.Graph V E)

def simpleOf (F : Finset E) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e ∈ F, G.ends e = s(x, y)
  symm := ⟨fun _ _ ⟨h, e, he, h'⟩ => ⟨fun h'' => h h''.symm, e, he, h'.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem reach {F : Finset E} {u v : V} (p : G.Walk u v) (hp : ∀ e ∈ p.edges, e ∈ F) :
    (simpleOf G F).Reachable u v := by
  induction p with
  | nil v => exact SimpleGraph.Reachable.refl _
  | @cons x y z e h p ih =>
    have ih' := ih (fun e' he' => hp e' (by simp [CombOpt.SpanningTree.Graph.Walk.edges, he']))
    by_cases hxy : x = y
    · subst hxy; exact ih'
    · exact (show (simpleOf G F).Adj x y from
        ⟨hxy, e, hp e (by simp [CombOpt.SpanningTree.Graph.Walk.edges]), h⟩).reachable.trans ih'

theorem card_le [Fintype V] [Nonempty V] {F : Finset E} (hF : G.SpanConnected F) :
    Fintype.card V ≤ F.card + 1 := by
  classical
  have hc : (simpleOf G F).Connected :=
    SimpleGraph.Connected.mk (fun u v => let ⟨p, hp⟩ := hF u v; reach G p hp)
  have h1 := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at h1
  have h2 : (simpleOf G F).edgeFinset ⊆ F.image G.ends := by
    intro z hz
    induction z using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hz
      obtain ⟨-, e, he, h⟩ := hz
      exact Finset.mem_image.mpr ⟨e, he, h⟩
  have h3 := (Finset.card_le_card h2).trans Finset.card_image_le
  omega

def app : {u v w : V} → G.Walk u v → G.Walk v w → G.Walk u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h p, q => .cons e h (app p q)

theorem app_edges {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (app G p q).edges = p.edges ++ q.edges := by
  induction p with
  | nil v => rfl
  | cons e h p ih => simp [app, CombOpt.SpanningTree.Graph.Walk.edges, ih]

def rev : {u v : V} → G.Walk u v → G.Walk v u
  | _, _, .nil v => .nil v
  | _, _, .cons e h p => app G (rev p) (.cons e (h.trans Sym2.eq_swap) (.nil _))

theorem rev_edges {u v : V} (p : G.Walk u v) (e : E) : e ∈ (rev G p).edges ↔ e ∈ p.edges := by
  induction p with
  | nil v => rfl
  | cons e' h p ih =>
    simp [rev, app_edges, CombOpt.SpanningTree.Graph.Walk.edges, ih, or_comm]

theorem reroute [DecidableEq E] {F : Finset E} {e0 : E} {a b : V} (h0 : G.ends e0 = s(a, b)) (q : G.Walk b a)
    (hq : ∀ e ∈ q.edges, e ∈ F.erase e0) {u v : V} (p : G.Walk u v)
    (hp : ∀ e ∈ p.edges, e ∈ F) : ∃ p' : G.Walk u v, ∀ e ∈ p'.edges, e ∈ F.erase e0 := by
  induction p with
  | nil v => exact ⟨.nil v, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
  | @cons x y z e h p ih =>
    obtain ⟨p', hp'⟩ :=
      ih (fun e' he' => hp e' (by simp [CombOpt.SpanningTree.Graph.Walk.edges, he']))
    by_cases he : e = e0
    · subst he
      rw [h0, Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨app G (rev G q) p', fun f hf => ?_⟩
        rw [app_edges, List.mem_append, rev_edges] at hf
        rcases hf with hf | hf
        · exact hq f hf
        · exact hp' f hf
      · refine ⟨app G q p', fun f hf => ?_⟩
        rw [app_edges, List.mem_append] at hf
        rcases hf with hf | hf
        · exact hq f hf
        · exact hp' f hf
    · refine ⟨.cons e h p', fun f hf => ?_⟩
      simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact Finset.mem_erase.mpr ⟨he, hp f (by simp [CombOpt.SpanningTree.Graph.Walk.edges])⟩
      · exact hp' f hf

theorem forest_of_card [Fintype V] [Nonempty V] {F : Finset E} (hF : G.SpanConnected F)
    (hcard : (F.card : ℤ) = Fintype.card V - 1) : G.IsForest F := by
  classical
  rintro ⟨v, p, ⟨hnd, -, hlen⟩, hpF⟩
  cases p with
  | nil => simp [CombOpt.SpanningTree.Graph.Walk.edges] at hlen
  | @cons _ w _ e0 h q =>
    simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.nodup_cons] at hnd
    have he0 : e0 ∈ F := hpF e0 (by simp [CombOpt.SpanningTree.Graph.Walk.edges])
    have hq : ∀ e ∈ q.edges, e ∈ F.erase e0 := fun e he =>
      Finset.mem_erase.mpr ⟨fun h' => hnd.1 (by rw [← h']; exact he),
        hpF e (by simp [CombOpt.SpanningTree.Graph.Walk.edges, he])⟩
    have hF' : G.SpanConnected (F.erase e0) := fun u u' =>
      let ⟨p, hp⟩ := hF u u'
      reroute G h q hq p hp
    have h1 := card_le G hF'
    rw [Finset.card_erase_of_mem he0] at h1
    have h2 : 1 ≤ F.card := Finset.card_pos.mpr ⟨e0, he0⟩
    omega

noncomputable def lift {F : Finset E} : {u v : V} → (simpleOf G F).Walk u v → G.Walk u v
  | _, _, .nil => .nil _
  | _, _, .cons h p => .cons (Classical.choose h.2) (Classical.choose_spec h.2).2 (lift p)

theorem lift_support {F : Finset E} {u v : V} (p : (simpleOf G F).Walk u v) :
    (lift G p).support = p.support := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [lift, CombOpt.SpanningTree.Graph.Walk.support, ih]

theorem lift_edges_map {F : Finset E} {u v : V} (p : (simpleOf G F).Walk u v) :
    (lift G p).edges.map G.ends = p.edges := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp [lift, CombOpt.SpanningTree.Graph.Walk.edges, ih, (Classical.choose_spec h.2).2]

theorem lift_edges_mem {F : Finset E} {u v : V} (p : (simpleOf G F).Walk u v) :
    ∀ e ∈ (lift G p).edges, e ∈ F := by
  induction p with
  | nil => simp [lift, CombOpt.SpanningTree.Graph.Walk.edges]
  | cons h p ih =>
    intro e he
    simp only [lift, CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at he
    rcases he with rfl | he
    · exact (Classical.choose_spec h.2).1
    · exact ih e he

theorem acyclic {F : Finset E} (hfor : G.IsForest F) : (simpleOf G F).IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w _ hadj p =>
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hc
    obtain ⟨hpath, hnot⟩ := hc
    set e := Classical.choose hadj.2 with he_def
    have hspec : e ∈ F ∧ G.ends e = s(v, w) := Classical.choose_spec hadj.2
    apply hfor
    refine ⟨v, .cons e hspec.2 (lift G p), ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.nodup_cons]
      refine ⟨fun hmem => hnot ?_, ?_⟩
      · rw [← lift_edges_map G p, ← hspec.2]
        exact List.mem_map_of_mem hmem
      · apply List.Nodup.of_map G.ends
        rw [lift_edges_map]
        exact hpath.isTrail.edges_nodup
    · simp only [CombOpt.SpanningTree.Graph.Walk.support, lift_support]
      have hne : p.support ≠ [] := by simp
      rw [List.dropLast_cons_of_ne_nil hne, List.nodup_cons]
      have hsplit := List.dropLast_append_getLast hne
      rw [SimpleGraph.Walk.getLast_support] at hsplit
      have hnd := hpath.support_nodup
      rw [← hsplit, List.nodup_append] at hnd
      refine ⟨fun hmem => ?_, hnd.1⟩
      exact hnd.2.2 v hmem v (by simp) rfl
    · simp [CombOpt.SpanningTree.Graph.Walk.edges]
    · intro f hf
      simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hspec.1
      · exact lift_edges_mem G p f hf

theorem card_of_forest [Fintype V] [Nonempty V] {F : Finset E} (hF : G.SpanConnected F)
    (hfor : G.IsForest F) : F.card + 1 = Fintype.card V := by
  classical
  have hloop : ∀ e ∈ F, ∀ x, G.ends e ≠ s(x, x) := by
    intro e he x h
    apply hfor
    refine ⟨x, .cons e h (.nil x), ?_, ?_⟩
    · simp [CombOpt.SpanningTree.Graph.IsCircuit, CombOpt.SpanningTree.Graph.Walk.edges,
        CombOpt.SpanningTree.Graph.Walk.support]
    · simp [CombOpt.SpanningTree.Graph.Walk.edges, he]
  have hinj : Set.InjOn G.ends F := by
    intro e1 he1 e2 he2 heq
    by_contra hne
    generalize hz : G.ends e1 = z at heq
    induction z using Sym2.ind with
    | _ x y =>
      by_cases hxy : x = y
      · subst hxy; exact hloop e1 he1 x hz
      · apply hfor
        refine ⟨x, .cons e1 hz (.cons e2 (heq.symm.trans Sym2.eq_swap) (.nil x)), ?_, ?_⟩
        · simp [CombOpt.SpanningTree.Graph.IsCircuit, CombOpt.SpanningTree.Graph.Walk.edges,
            CombOpt.SpanningTree.Graph.Walk.support, hne, hxy]
        · simp [CombOpt.SpanningTree.Graph.Walk.edges, Finset.mem_coe.mp he1, Finset.mem_coe.mp he2]
  have hedges : (simpleOf G F).edgeFinset = F.image G.ends := by
    ext z
    induction z using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image]
      constructor
      · rintro ⟨-, e, he, h⟩; exact ⟨e, he, h⟩
      · rintro ⟨e, he, h⟩
        refine ⟨fun hxy => hloop e he x (hxy ▸ h), e, he, h⟩
  have htree : (simpleOf G F).IsTree :=
    ⟨SimpleGraph.Connected.mk (fun u v => let ⟨p, hp⟩ := hF u v; reach G p hp), acyclic G hfor⟩
  have h := htree.card_edgeFinset
  rwa [hedges, Finset.card_image_of_injOn hinj] at h

end SpanTreeCardAux

theorem solution {V E : Type*} [Fintype V] [Nonempty V] [Fintype E]
    (G : CombOpt.SpanningTree.Graph V E) (F : Finset E) (hF : G.SpanConnected F) :
    G.IsSpanningTree F ↔ (F.card : ℤ) = Fintype.card V - 1 := by
  constructor
  · rintro ⟨-, hfor⟩
    have := SpanTreeCardAux.card_of_forest G hF hfor
    omega
  · intro h
    exact ⟨hF, SpanTreeCardAux.forest_of_card G hF h⟩
