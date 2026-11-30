-- Prove2me | solution 1 for CombOpt.TutteBerge.theorem_5_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T14:30:28.862327+00:00
-- url     : https://prove2.me/submissions/61457f93-d1a0-4742-9f67-3aa9505ef16e

import Mathlib
import Definitions.hex_f8.hex_26.Def_CombOpt_TutteBerge_Multigraph
import Definitions.hex_7b.hex_32.Def_CombOpt_TutteBerge_Multigraph_IsPerfectMatching
import Definitions.hex_04.hex_22.Def_CombOpt_TutteBerge_Multigraph_deleteNodes
import Definitions.hex_8a.hex_c1.Def_CombOpt_TutteBerge_Multigraph_oddComponentCount

/-!
Informal proof: transfer to Mathlib's `SimpleGraph.tutte` on `H = G.toSimple`.
1. `G` has a perfect matching iff `H` has one. A multigraph perfect matching `M` has no loops,
   so `{s(u,v) : ∃ e ∈ M, ends e = s(u,v)}` is a spanning subgraph of `H` in which each node
   has exactly one neighbour. Conversely, for a perfect matching `M'` of `H`, pick one edge
   `c z` of `G` with ends `z` for each edge `z` of `M'`; these edges form a perfect matching
   (two of them sharing a node `v` have ends `s(v,w)`, `s(v,w')`, and `w = w'` by uniqueness).
2. For each `A`, `(G \ A).toSimple` is isomorphic to `((⊤ : H.Subgraph).deleteVerts A).coe`
   (same nodes `V \ A`; adjacency is "distinct and joined by an edge of `G`" on both sides), so
   the two graphs have equally many odd components.
3. Then `SimpleGraph.tutte` is exactly the statement.
-/

open CombOpt.TutteBerge

namespace TutteThm53Aux

variable {V E : Type*} (G : Multigraph V E)

lemma toSimple_adj {u v : V} : G.toSimple.Adj u v ↔ u ≠ v ∧ ∃ e, G.ends e = s(u, v) := by
  simp only [Multigraph.toSimple, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, ⟨e, he⟩ | ⟨e, he⟩⟩
    · exact ⟨h, e, he⟩
    · exact ⟨h, e, he.trans Sym2.eq_swap⟩
  · rintro ⟨h, e, he⟩
    exact ⟨h, Or.inl ⟨e, he⟩⟩

lemma deleteNodes_ends_iff (A : Set V) (x y : {v // v ∉ A}) :
    (∃ e', (G.deleteNodes A).ends e' = s(x, y)) ↔ ∃ e, G.ends e = s(x.1, y.1) := by
  constructor
  · rintro ⟨e', he'⟩
    refine ⟨e'.1, ?_⟩
    rw [← Sym2.pmap_subtype_map_subtypeVal (G.ends e'.1) e'.2]
    change Sym2.map Subtype.val ((G.deleteNodes A).ends e') = _
    rw [he', Sym2.map_mk]
  · rintro ⟨e, he⟩
    have hA : ∀ v ∈ G.ends e, v ∉ A := by
      intro v hv
      rw [he, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact x.2
      · exact y.2
    refine ⟨⟨e, hA⟩, ?_⟩
    apply Sym2.map.injective Subtype.val_injective
    change Sym2.map Subtype.val ((G.ends e).pmap Subtype.mk hA) = _
    rw [Sym2.pmap_subtype_map_subtypeVal, he, Sym2.map_mk]

/-- `(G \ A).toSimple` is isomorphic to `G.toSimple` with `A` deleted, in Mathlib's form. -/
def deleteIso (A : Set V) :
    (G.deleteNodes A).toSimple ≃g ((⊤ : G.toSimple.Subgraph).deleteVerts A).coe where
  toFun x := ⟨x.1, by simp [x.2]⟩
  invFun x := ⟨x.1, by have := x.2; simp only [SimpleGraph.Subgraph.deleteVerts_verts,
    SimpleGraph.Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ, true_and] at this; exact this⟩
  left_inv x := rfl
  right_inv x := rfl
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, SimpleGraph.Subgraph.coe_adj,
      SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj,
      SimpleGraph.Subgraph.verts_top, Set.mem_univ, true_and, x.2, y.2, not_false_eq_true]
    rw [toSimple_adj, toSimple_adj, deleteNodes_ends_iff, Ne, Ne, Subtype.ext_iff]

lemma oc_eq [Finite V] (A : Set V) :
    (G.deleteNodes A).oddComponentCount =
      ((⊤ : G.toSimple.Subgraph).deleteVerts A).coe.oddComponents.ncard := by
  set φ := deleteIso G A
  have hsupp : ∀ C, (φ.connectedComponentEquiv C).supp.ncard = C.supp.ncard := by
    intro C
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (SimpleGraph.ConnectedComponent.isoEquivSupp φ C)).symm
  unfold Multigraph.oddComponentCount
  refine Set.ncard_congr (fun C _ => φ.connectedComponentEquiv C) ?_ ?_ ?_
  · intro C hC
    change Odd _
    rw [hsupp]
    exact hC
  · intro a b _ _ h
    exact φ.connectedComponentEquiv.injective h
  · intro C' hC'
    refine ⟨φ.connectedComponentEquiv.symm C', ?_, Equiv.apply_symm_apply _ _⟩
    change Odd _
    rw [← hsupp, Equiv.apply_symm_apply]
    exact hC'

lemma pm_iff : (∃ M : Set E, G.IsPerfectMatching M) ↔
    ∃ M : G.toSimple.Subgraph, M.IsPerfectMatching := by
  constructor
  · rintro ⟨M, hM, hcov⟩
    let K : SimpleGraph V := SimpleGraph.fromRel (fun u v => ∃ e ∈ M, G.ends e = s(u, v))
    have hK : K ≤ G.toSimple := by
      intro u v h
      simp only [K, SimpleGraph.fromRel_adj] at h
      rw [toSimple_adj]
      obtain ⟨hne, ⟨e, -, he⟩ | ⟨e, -, he⟩⟩ := h
      · exact ⟨hne, e, he⟩
      · exact ⟨hne, e, he.trans Sym2.eq_swap⟩
    refine ⟨G.toSimple.toSubgraph K hK, ?_⟩
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨e, he, hve⟩ := hcov v
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hve
    have hwv : v ≠ w := by
      rintro rfl
      exact hM.1 e he (hw ▸ Sym2.mk_isDiag_iff.mpr rfl)
    refine ⟨w, ?_, ?_⟩
    · change K.Adj v w
      simp only [K, SimpleGraph.fromRel_adj]
      exact ⟨hwv, Or.inl ⟨e, he, hw⟩⟩
    · intro w' hw'
      change K.Adj v w' at hw'
      simp only [K, SimpleGraph.fromRel_adj] at hw'
      obtain ⟨-, h'⟩ := hw'
      have : ∃ f ∈ M, G.ends f = s(v, w') := by
        rcases h' with ⟨f, hf, hfe⟩ | ⟨f, hf, hfe⟩
        · exact ⟨f, hf, hfe⟩
        · exact ⟨f, hf, hfe.trans Sym2.eq_swap⟩
      obtain ⟨f, hf, hfe⟩ := this
      have hef : f = e := hM.2 f hf e he v (hfe ▸ Sym2.mem_mk_left _ _) hve
      subst hef
      rw [hfe] at hw
      exact Sym2.congr_right.mp hw
  · rintro ⟨M', hM'⟩
    have hedge : ∀ z ∈ M'.edgeSet, ∃ e, G.ends e = z := by
      intro z hz
      induction z using Sym2.ind with
      | h u v =>
        rw [SimpleGraph.Subgraph.mem_edgeSet] at hz
        exact ((toSimple_adj G).mp (M'.adj_sub hz)).2
    choose c hc using hedge
    have huniq := (SimpleGraph.Subgraph.isPerfectMatching_iff (M := M')).mp hM'
    refine ⟨{e | ∃ z, ∃ hz : z ∈ M'.edgeSet, e = c z hz}, ⟨?_, ?_⟩, ?_⟩
    · rintro e ⟨z, hz, rfl⟩
      rw [hc]
      exact G.toSimple.not_isDiag_of_mem_edgeSet (M'.edgeSet_subset hz)
    · rintro e ⟨z1, hz1, rfl⟩ f ⟨z2, hz2, rfl⟩ v hv1 hv2
      rw [hc] at hv1 hv2
      obtain ⟨w1, rfl⟩ := Sym2.mem_iff_exists.mp hv1
      obtain ⟨w2, rfl⟩ := Sym2.mem_iff_exists.mp hv2
      have h1 : M'.Adj v w1 := hz1
      have h2 : M'.Adj v w2 := hz2
      obtain ⟨w, -, hw⟩ := huniq v
      have : w1 = w2 := (hw w1 h1).trans (hw w2 h2).symm
      subst this
      rfl
    · intro v
      obtain ⟨w, hw, -⟩ := huniq v
      have hz : s(v, w) ∈ M'.edgeSet := hw
      exact ⟨c _ hz, ⟨_, hz, rfl⟩, by rw [hc]; exact Sym2.mem_mk_left _ _⟩

end TutteThm53Aux

open TutteThm53Aux in
theorem solution {V E : Type*} [Finite V] [Finite E] (G : Multigraph V E) :
    (∃ M : Set E, G.IsPerfectMatching M) ↔
      ∀ A : Set V, (G.deleteNodes A).oddComponentCount ≤ A.ncard := by
  rw [pm_iff, SimpleGraph.tutte]
  refine forall_congr' fun A => ?_
  rw [SimpleGraph.IsTutteViolator, oc_eq, not_lt]
