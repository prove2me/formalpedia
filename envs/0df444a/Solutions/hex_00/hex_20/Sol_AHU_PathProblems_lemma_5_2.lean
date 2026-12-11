-- Prove2me | solution 1 for AHU.PathProblems.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:43:05.444707+00:00
-- url     : https://prove2.me/submissions/8873079e-6c61-44b0-926f-8121e7fce129

import Mathlib
import Definitions.hex_38.hex_62.Def_AHU_PathProblems_SpanningTree

set_option autoImplicit false

namespace AHU.PathProblems

open SimpleGraph

theorem lemma_5_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected)
    (c : Sym2 V → ℝ) (F : SimpleGraph V) (hFG : F ≤ G) (hF : F.IsAcyclic)
    (hk : 1 < Nat.card F.ConnectedComponent) (V₁ : F.ConnectedComponent) (v w : V)
    (he : G.Adj v w) (heT : s(v, w) ∉ F.edgeSet)
    (hv : F.connectedComponentMk v = V₁) (hw : F.connectedComponentMk w ≠ V₁)
    (hmin : ∀ x y : V, G.Adj x y → s(x, y) ∉ F.edgeSet → F.connectedComponentMk x = V₁ →
      F.connectedComponentMk y ≠ V₁ → c s(v, w) ≤ c s(x, y)) :
    ∃ H : SimpleGraph V, AHU.PathProblems.IsSpanningTree G H ∧ F ≤ H ∧ H.Adj v w ∧
      ∀ H' : SimpleGraph V, AHU.PathProblems.IsSpanningTree G H' → F ≤ H' → AHU.PathProblems.edgeCost c H ≤ AHU.PathProblems.edgeCost c H' := by
  classical
  set e₀ : Sym2 V := s(v, w) with he₀def
  have hne_vw : v ≠ w := he.ne
  have hnotreachF : ¬ F.Reachable v w := by
    intro hr
    have h1 : F.connectedComponentMk v = F.connectedComponentMk w :=
      SimpleGraph.ConnectedComponent.sound hr
    rw [hv] at h1
    exact hw h1.symm
  have hadjF' : (F ⊔ SimpleGraph.edge v w).Adj v w := by
    rw [SimpleGraph.sup_adj]
    exact Or.inr (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hne_vw⟩)
  have hF'acyc : (F ⊔ SimpleGraph.edge v w).IsAcyclic :=
    hF.sup_edge_of_not_reachable hnotreachF
  have hF'leG : F ⊔ SimpleGraph.edge v w ≤ G := by
    rw [sup_le_iff]
    refine ⟨hFG, ?_⟩
    intro a b hab
    rw [SimpleGraph.edge_adj] at hab
    obtain ⟨h1, -⟩ := hab
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    · exact he.symm
  obtain ⟨H₀, hH₀ge, hH₀leG, hH₀tree⟩ :=
    hG.exists_isTree_le_of_le_of_isAcyclic hF'leG hF'acyc
  haveI : Fintype (SimpleGraph V) := Fintype.ofFinite _
  set S : Finset (SimpleGraph V) :=
    Finset.univ.filter (fun H => F ⊔ SimpleGraph.edge v w ≤ H ∧ H ≤ G ∧ H.IsTree) with hSdef
  have hH₀mem : H₀ ∈ S := by
    rw [hSdef, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hH₀ge, hH₀leG, hH₀tree⟩
  obtain ⟨H, hHS, hHmin⟩ := Finset.exists_min_image S (edgeCost c) ⟨H₀, hH₀mem⟩
  rw [hSdef, Finset.mem_filter] at hHS
  obtain ⟨_, hFHedge, hHleG, hHtree⟩ := hHS
  have hFH : F ≤ H := le_trans le_sup_left hFHedge
  have hHadj : H.Adj v w := hFHedge hadjF'
  have hHspan : IsSpanningTree G H := ⟨hHleG, hHtree⟩
  refine ⟨H, hHspan, hFH, hHadj, ?_⟩
  intro H' hH'span hFH'
  obtain ⟨hH'leG, hH'tree⟩ := hH'span
  -- Helper: edgeCost as Finset sum over edgeFinset
  have hcost : ∀ Tx : SimpleGraph V, True := fun _ => trivial
  -- Compare via Finset sums: edgeCost c Tx = ∑ e ∈ Tx.edgeFinset, c e
  have hcost_eq : ∀ Tx : SimpleGraph V, edgeCost c Tx = ∑ e ∈ (Finset.univ.filter (fun e => e ∈ Tx.edgeFinset)), c e := by
    intro Tx
    unfold edgeCost
    congr 1
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  by_cases heH' : e₀ ∈ H'.edgeSet
  · apply hHmin
    rw [hSdef, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, hH'leG, hH'tree⟩
    rw [sup_le_iff]
    refine ⟨hFH', ?_⟩
    intro a b hab
    rw [SimpleGraph.edge_adj] at hab
    obtain ⟨h1, -⟩ := hab
    have hxy' : s(a, b) = e₀ := by
      rw [he₀def]
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [Sym2.eq_swap]
    have hmem : s(a, b) ∈ H'.edgeSet := hxy' ▸ heH'
    exact (SimpleGraph.mem_edgeSet H').mp hmem
  obtain ⟨p, hp_path, hp_uniq⟩ := hH'tree.existsUnique_path v w
  have hv_mem : v ∈ V₁.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]; exact hv
  have hw_notmem : w ∉ V₁.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]; exact hw
  obtain ⟨d, hd_darts, hd1, hd2⟩ := p.exists_boundary_dart V₁.supp hv_mem hw_notmem
  set x := d.fst with hxdef
  set y := d.snd with hydef
  have hadj_xy : H'.Adj x y := d.adj
  have hxcomp : F.connectedComponentMk x = V₁ := by
    rw [← SimpleGraph.ConnectedComponent.mem_supp_iff]; exact hd1
  have hycomp : F.connectedComponentMk y ≠ V₁ := by
    intro hbad
    apply hd2
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]; exact hbad
  have hxy_edge_mem_p : s(x, y) ∈ p.edges := by
    have h : d.edge ∈ p.edges := by
      rw [SimpleGraph.Walk.edges_eq_map_darts]
      exact List.mem_map.mpr ⟨d, hd_darts, rfl⟩
    exact h
  have hsxy_notF : s(x, y) ∉ F.edgeSet := by
    intro hbad
    have hadjF : F.Adj x y := (SimpleGraph.mem_edgeSet F).mp hbad
    have hcc : F.connectedComponentMk x = F.connectedComponentMk y :=
      SimpleGraph.ConnectedComponent.sound hadjF.reachable
    rw [hxcomp] at hcc
    exact hycomp hcc.symm
  have hcle : c e₀ ≤ c s(x, y) := hmin x y (hH'leG hadj_xy) hsxy_notF hxcomp hycomp
  set K : SimpleGraph V := H'.deleteEdges {s(x, y)} with hKdef
  have hKleH' : K ≤ H' := SimpleGraph.deleteEdges_le _
  have hKleG : K ≤ G := le_trans hKleH' hH'leG
  have hFleK : F ≤ K := by
    intro a b hab
    have h1 : s(a, b) ∈ F.edgeSet := (SimpleGraph.mem_edgeSet F).mpr hab
    rw [hKdef, SimpleGraph.deleteEdges_adj]
    refine ⟨hFH' hab, ?_⟩
    intro hmem
    have hbad : s(a, b) = s(x, y) := Set.mem_singleton_iff.mp hmem
    exact hsxy_notF (hbad ▸ h1)
  have hKacyc : K.IsAcyclic := hH'tree.isAcyclic.anti hKleH'
  have hnotreachK : ¬ K.Reachable v w := by
    intro hr
    obtain ⟨qK⟩ := hr
    set qKp := qK.toPath with hqKpdef
    have hqKp_path : (qKp : K.Walk v w).IsPath := qKp.isPath
    have hqH_path : (qKp.1.mapLe hKleH').IsPath := by simpa using hqKp_path
    have heq : qKp.1.mapLe hKleH' = p := hp_uniq _ hqH_path
    have hmem : s(x, y) ∈ (qKp.1.mapLe hKleH').edges := heq ▸ hxy_edge_mem_p
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hmem
    have hKedge : s(x, y) ∈ K.edgeSet := qKp.1.edges_subset_edgeSet hmem
    rw [hKdef, SimpleGraph.edgeSet_deleteEdges] at hKedge
    exact hKedge.2 (Set.mem_singleton_iff.mpr rfl)
  set H'' := K ⊔ SimpleGraph.edge v w with hH''def
  have hH''acyc : H''.IsAcyclic := hKacyc.sup_edge_of_not_reachable hnotreachK
  have hH''leG : H'' ≤ G := by
    rw [hH''def, sup_le_iff]
    refine ⟨hKleG, ?_⟩
    intro a b hab
    rw [SimpleGraph.edge_adj] at hab
    obtain ⟨h1, -⟩ := hab
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    · exact he.symm
  have hedge_le_H'' : SimpleGraph.edge v w ≤ H'' := le_sup_right
  have hadj_H''_vw : H''.Adj v w :=
    hedge_le_H'' (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hne_vw⟩)
  -- Reachabilities in K: transfer subwalks of p (edges avoid s(x,y) by nodup + dart position).
  have hx_in_p : x ∈ p.support := p.fst_mem_support_of_mem_edges hxy_edge_mem_p
  have hy_in_p : y ∈ p.support := p.snd_mem_support_of_mem_edges hxy_edge_mem_p
  have hne_xy : x ≠ y := hadj_xy.ne
  obtain ⟨i, hi_lt, hi_eq⟩ : ∃ i, i < p.length ∧ p.getVert i = x ∧ p.getVert (i + 1) = y := by
    obtain ⟨j, hj, hjd⟩ := List.mem_iff_getElem.mp hd_darts
    refine ⟨j, by rwa [SimpleGraph.Walk.length_darts] at hj, ?_, ?_⟩
    · have h1 := SimpleGraph.Walk.fst_darts_getElem hj
      rw [hjd] at h1
      have hj2 : j < p.length := by rwa [SimpleGraph.Walk.length_darts] at hj
      have h2 : p.support.dropLast[j]'(by
          rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega) =
          p.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
        List.getElem_dropLast _
      have h3 := p.getVert_eq_support_getElem (n := j) hj2.le
      rw [hxdef, h3, h1, h2]
    · have h2a := SimpleGraph.Walk.snd_darts_getElem hj
      rw [hjd] at h2a
      have hj2 : j < p.length := by rwa [SimpleGraph.Walk.length_darts] at hj
      have h2 : p.support.tail[j]'(by
          rw [List.length_tail, SimpleGraph.Walk.length_support]; omega) =
          p.support[j + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
        List.getElem_tail _
      have h3 := p.getVert_eq_support_getElem (n := j + 1) hj2
      rw [hydef, h3, h2a, h2]
  obtain ⟨hgi2, hgy2⟩ := hi_eq
  have hidx_x : p.support.idxOf x = i := by
    have hinj := hp_path.getVert_injOn
    have hgi : p.getVert (p.support.idxOf x) = x := p.getVert_support_idxOf hx_in_p
    have hmemx : p.support.idxOf x ∈ {j | j ≤ p.length} := by
      simp only [Set.mem_setOf_eq]
      have hh := List.idxOf_lt_length_of_mem hx_in_p
      rw [SimpleGraph.Walk.length_support] at hh; omega
    have hmemi : i ∈ {j | j ≤ p.length} := by simp only [Set.mem_setOf_eq]; omega
    exact hinj hmemx hmemi (by rw [hgi, hgi2])
  have hidx_y : p.support.idxOf y = i + 1 := by
    have hinj := hp_path.getVert_injOn
    have hgy : p.getVert (p.support.idxOf y) = y := p.getVert_support_idxOf hy_in_p
    have hmemy : p.support.idxOf y ∈ {j | j ≤ p.length} := by
      simp only [Set.mem_setOf_eq]
      have hh := List.idxOf_lt_length_of_mem hy_in_p
      rw [SimpleGraph.Walk.length_support] at hh; omega
    have hmemi1 : i + 1 ∈ {j | j ≤ p.length} := by simp only [Set.mem_setOf_eq]; omega
    exact hinj hmemy hmemi1 (by rw [hgy, hgy2])
  -- takeUntil to x avoids s(x,y): membership would put y in its support, forcing idxOf y < idxOf x+1,
  -- contradicting idxOf y = i+1, idxOf x = i.
  have hsxy_not_take : s(x, y) ∉ (p.takeUntil x hx_in_p).edges := by
    intro hmem
    have hy_t : y ∈ (p.takeUntil x hx_in_p).support :=
      (p.takeUntil x hx_in_p).snd_mem_support_of_mem_edges hmem
    have hsupp : (p.takeUntil x hx_in_p).support = p.support.take (p.support.idxOf x + 1) := by
      rw [p.takeUntil_eq_take hx_in_p, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_take]
    rw [hsupp] at hy_t
    have hlt1 : p.support.idxOf y < p.support.idxOf x + 1 :=
      (List.mem_take_iff_idxOf_lt hy_in_p).mp hy_t
    omega
  have hedge_avoid_K : ∀ e ∈ (p.takeUntil x hx_in_p).edges, e ∈ K.edgeSet := by
    intro e he
    have heH : e ∈ H'.edgeSet := p.edges_subset_edgeSet (p.edges_takeUntil_subset_edges hx_in_p he)
    rw [hKdef, SimpleGraph.edgeSet_deleteEdges]
    refine ⟨heH, ?_⟩
    intro hsing
    have h1 : e = s(x, y) := Set.mem_singleton_iff.mp hsing
    exact hsxy_not_take (h1 ▸ he)
  have hreach_vx_K : K.Reachable v x :=
    ⟨(p.takeUntil x hx_in_p).transfer K hedge_avoid_K⟩
  -- dropUntil from y avoids s(x,y): edges are p.edges.drop (i+1); idxOf s(x,y) = i (nodup).
  have hsxy_not_drop : s(x, y) ∉ (p.dropUntil y hy_in_p).edges := by
    intro hmem
    have hnodup := SimpleGraph.Walk.edges_nodup_of_support_nodup hp_path.support_nodup
    have hidx : p.edges.idxOf s(x, y) = i := by
      have hpos : i < p.edges.length := by rw [SimpleGraph.Walk.length_edges]; exact hi_lt
      have hget : p.edges[i]'(hpos) = s(x, y) := by
        rw [SimpleGraph.Walk.getElem_edges hpos, hgi2, hgy2]
      have hh := hnodup.idxOf_getElem i hpos
      rw [hget] at hh
      exact hh
    have hdrop : (p.dropUntil y hy_in_p).edges = p.edges.drop (i + 1) := by
      rw [p.dropUntil_eq_drop hy_in_p, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_drop, hidx_y]
    rw [hdrop] at hmem
    have hle : i + 1 ≤ p.edges.idxOf s(x, y) := by
      have hsplit : p.edges.take (i + 1) ++ p.edges.drop (i + 1) = p.edges :=
        List.take_append_drop (i + 1) p.edges
      obtain ⟨_, _, hdisj2⟩ := (by rw [← hsplit] at hnodup; exact List.nodup_append.mp hnodup)
      have hmem2 : s(x, y) ∉ p.edges.take (i + 1) := fun h => hdisj2 _ h _ hmem rfl
      have hlen_le : i + 1 ≤ p.edges.length := by
        have h1 : 0 < (p.edges.drop (i + 1)).length :=
          List.length_pos_of_ne_nil (List.ne_nil_of_mem hmem)
        rw [List.length_drop] at h1; omega
      have htlen : (p.edges.take (i + 1)).length = i + 1 := by
        rw [List.length_take]; exact Nat.min_eq_left hlen_le
      have hidx2 : p.edges.idxOf s(x, y) =
          (p.edges.take (i + 1) ++ p.edges.drop (i + 1)).idxOf s(x, y) := by rw [hsplit]
      rw [List.idxOf_append, if_neg hmem2, htlen] at hidx2
      omega
    omega
  have hedge_avoid_K2 : ∀ e ∈ (p.dropUntil y hy_in_p).edges, e ∈ K.edgeSet := by
    intro e he
    have heH : e ∈ H'.edgeSet := p.edges_subset_edgeSet (p.edges_dropUntil_subset_edges hy_in_p he)
    rw [hKdef, SimpleGraph.edgeSet_deleteEdges]
    refine ⟨heH, ?_⟩
    intro hsing
    have h1 : e = s(x, y) := Set.mem_singleton_iff.mp hsing
    exact hsxy_not_drop (h1 ▸ he)
  have hreach_yw_K : K.Reachable y w :=
    ⟨(p.dropUntil y hy_in_p).transfer K hedge_avoid_K2⟩
  -- Every H'-edge gives H''-reachability: non-crossing edges lie in K ⊆ H'';
  -- the crossing edge s(x,y) reroutes x-K-v-w-y in H''.
  have hKleH'' : K ≤ H'' := le_sup_left
  have hstep : ∀ {a b : V}, H'.Adj a b → H''.Reachable a b := by
    intro a b hab
    by_cases hcross : s(a, b) = s(x, y)
    · rw [Sym2.eq_iff] at hcross
      have hxy'' : H''.Reachable x y := by
        have h1 : H''.Reachable x v :=
          (hreach_vx_K.symm).mono' hKleH'' x v
        have h2 : H''.Reachable v w := hadj_H''_vw.reachable
        have h3 : H''.Reachable w y :=
          (hreach_yw_K.symm).mono' hKleH'' w y
        exact h1.trans (h2.trans h3)
      rcases hcross with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy''
      · exact hxy''.symm
    · have hadjK : K.Adj a b := by
        rw [hKdef, SimpleGraph.deleteEdges_adj]
        exact ⟨hab, fun hmem => hcross (Set.mem_singleton_iff.mp hmem)⟩
      exact hadjK.reachable.mono' hKleH'' a b
  have hH''pre : H''.Preconnected := by
    intro a b
    have h := (hH'tree.connected).preconnected a b
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl a
    | tail hab hbc ih =>
      exact ih.trans (hstep hbc)
  have hnonemptyV : Nonempty V := hH'tree.connected.nonempty
  haveI : Nonempty V := hnonemptyV
  have hH''conn : H''.Connected := ⟨hH''pre⟩
  -- Edge counts: |H''| = |K| + 1 = |H'| (H' tree), then isTree_iff_connected_and_card.
  have hnotreach_vw_K : ¬ K.Reachable v w := hnotreachK
  have hnotadj_vw_K : ¬ K.Adj v w := fun h => hnotreach_vw_K h.reachable
  have hcardH'' : Nat.card H''.edgeSet + 1 = Nat.card V := by
    have h1 : H''.edgeFinset.card = K.edgeFinset.card + 1 := by
      show (K ⊔ SimpleGraph.edge v w).edgeFinset.card = K.edgeFinset.card + 1
      exact SimpleGraph.card_edgeFinset_sup_edge K hnotadj_vw_K hne_vw
    have h2 : K.edgeFinset = H'.edgeFinset.erase s(x, y) := by
      ext e
      show e ∈ (H'.deleteEdges {s(x, y)}).edgeFinset ↔ e ∈ H'.edgeFinset.erase s(x, y)
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Finset.mem_erase, Set.mem_diff, Set.mem_singleton_iff]
      exact and_comm
    have hmem : s(x, y) ∈ H'.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset]
      exact (SimpleGraph.mem_edgeSet H').mpr hadj_xy
    have h3 : K.edgeFinset.card + 1 = H'.edgeFinset.card := by
      rw [h2]; exact Finset.card_erase_add_one hmem
    have h4 := hH'tree.card_edgeFinset
    have h5 : Nat.card H''.edgeSet = H''.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    have h6 : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
    omega
  have hH''tree : H''.IsTree :=
    SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hH''conn, hcardH''⟩
  have hFH'' : F ⊔ SimpleGraph.edge v w ≤ H'' := by
    rw [sup_le_iff]
    exact ⟨le_trans hFleK le_sup_left, le_sup_right⟩
  have hH''mem : H'' ∈ S := by
    rw [hSdef, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hFH'', hH''leG, hH''tree⟩
  have hcost_le : edgeCost c H ≤ edgeCost c H'' := hHmin H'' hH''mem
  -- Cost comparison: H'' = K + e₀, H' = K + s(x,y), and c e₀ ≤ c s(x,y).
  have hH''filter : Finset.univ.filter (· ∈ H''.edgeSet) =
      insert e₀ (Finset.univ.filter (· ∈ K.edgeSet)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [hH''def, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · have h1 : e = s(v, w) := by
          rw [Set.mem_diff] at h
          exact Set.mem_singleton_iff.mp h.1
        exact Or.inl (h1 ▸ (show s(v, w) = e₀ from rfl))
    · rintro (rfl | h)
      · right
        rw [Set.mem_diff]
        exact ⟨Set.mem_singleton_iff.mpr rfl,
          fun hdiag => by
            rw [Sym2.mem_diagSet] at hdiag
            exact hne_vw hdiag⟩
      · exact Or.inl h
  have hH'filter : Finset.univ.filter (· ∈ H'.edgeSet) =
      insert s(x, y) (Finset.univ.filter (· ∈ K.edgeSet)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro he
      by_cases h1 : e = s(x, y)
      · exact Or.inl h1
      · refine Or.inr ?_
        rw [hKdef, SimpleGraph.edgeSet_deleteEdges]
        exact ⟨he, fun hsing => h1 (Set.mem_singleton_iff.mp hsing)⟩
    · rintro (rfl | h)
      · exact (SimpleGraph.mem_edgeSet H').mpr hadj_xy
      · rw [hKdef, SimpleGraph.edgeSet_deleteEdges] at h
        exact h.1
  have he₀_notin : e₀ ∉ Finset.univ.filter (· ∈ K.edgeSet) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hmem
    have h1 : e₀ ∈ H'.edgeSet := by
      have h2 : e₀ ∈ K.edgeSet := hmem
      rw [hKdef, SimpleGraph.edgeSet_deleteEdges] at h2
      exact h2.1
    exact heH' h1
  have hsxy_notin : s(x, y) ∉ Finset.univ.filter (· ∈ K.edgeSet) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hmem
    rw [hKdef, SimpleGraph.edgeSet_deleteEdges] at hmem
    exact hmem.2 (Set.mem_singleton_iff.mpr rfl)
  have hcostE : ∀ Tx : SimpleGraph V, edgeCost c Tx = ∑ e ∈ Tx.edgeFinset, c e := by
    intro Tx
    classical
    haveI : Fintype Tx.edgeSet := Fintype.ofFinite _
    unfold edgeCost
    congr 1
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  have he₀_notinK : e₀ ∉ K.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]
    intro hmem
    apply heH'
    have h2 : e₀ ∈ K.edgeSet := hmem
    rw [hKdef, SimpleGraph.edgeSet_deleteEdges] at h2
    exact h2.1
  have hsxy_notinK : s(x, y) ∉ K.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]
    intro hmem
    rw [hKdef, SimpleGraph.edgeSet_deleteEdges] at hmem
    exact hmem.2 (Set.mem_singleton_iff.mpr rfl)
  have hfinH'' : H''.edgeFinset = insert e₀ K.edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert]
    show e ∈ H''.edgeSet ↔ e = e₀ ∨ e ∈ K.edgeSet
    rw [hH''def, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · have h1 : e = s(v, w) := h.1
        exact Or.inl h1
    · rintro (rfl | h)
      · exact Or.inr ⟨Set.mem_singleton_iff.mpr rfl,
          fun hdiag => hne_vw (Sym2.mem_diagSet.mp hdiag)⟩
      · exact Or.inl h
  have hfinH' : H'.edgeFinset = insert s(x, y) K.edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert]
    show e ∈ H'.edgeSet ↔ e = s(x, y) ∨ e ∈ K.edgeSet
    constructor
    · intro he
      by_cases h1 : e = s(x, y)
      · exact Or.inl h1
      · refine Or.inr ?_
        show e ∈ (H'.deleteEdges {s(x, y)}).edgeSet
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨he, fun hsing => h1 (Set.mem_singleton_iff.mp hsing)⟩
    · rintro (rfl | h)
      · exact (SimpleGraph.mem_edgeSet H').mpr hadj_xy
      · have h2 : e ∈ (H'.deleteEdges {s(x, y)}).edgeSet := h
        rw [SimpleGraph.edgeSet_deleteEdges] at h2
        exact h2.1
  have hcost_insert : ∀ (Tx Ty : SimpleGraph V) (a : Sym2 V),
      (∀ e, e ∈ Tx.edgeSet ↔ e = a ∨ e ∈ Ty.edgeSet) →
      a ∉ Ty.edgeSet →
      edgeCost c Tx = c a + edgeCost c Ty := by
    intro Tx Ty a h ha
    classical
    unfold edgeCost
    have hsum : (∑ e ∈ Finset.univ.filter (· ∈ Tx.edgeSet), c e) =
        ∑ e ∈ insert a (Finset.univ.filter (· ∈ Ty.edgeSet)), c e := by
      apply Finset.sum_congr _ (fun e _ => rfl)
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact h e
    rw [hsum, Finset.sum_insert (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ha)]
  have hsumH'' : edgeCost c H'' = c e₀ + edgeCost c K := by
    apply hcost_insert
    · intro e
      show e ∈ H''.edgeSet ↔ e = e₀ ∨ e ∈ K.edgeSet
      rw [hH''def, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge]
      constructor
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl h.1
      · rintro (rfl | h)
        · exact Or.inr ⟨Set.mem_singleton_iff.mpr rfl,
            fun hdiag => hne_vw (Sym2.mem_diagSet.mp hdiag)⟩
        · exact Or.inl h
    · intro hmem
      apply heH'
      have h2 : e₀ ∈ K.edgeSet := hmem
      rw [hKdef, SimpleGraph.edgeSet_deleteEdges] at h2
      exact h2.1
  have hsumH' : edgeCost c H' = c s(x, y) + edgeCost c K := by
    apply hcost_insert
    · intro e
      show e ∈ H'.edgeSet ↔ e = s(x, y) ∨ e ∈ K.edgeSet
      constructor
      · intro he
        by_cases h1 : e = s(x, y)
        · exact Or.inl h1
        · refine Or.inr ?_
          show e ∈ (H'.deleteEdges {s(x, y)}).edgeSet
          rw [SimpleGraph.edgeSet_deleteEdges]
          exact ⟨he, fun hsing => h1 (Set.mem_singleton_iff.mp hsing)⟩
      · rintro (rfl | h)
        · exact (SimpleGraph.mem_edgeSet H').mpr hadj_xy
        · have h2 : e ∈ (H'.deleteEdges {s(x, y)}).edgeSet := h
          rw [SimpleGraph.edgeSet_deleteEdges] at h2
          exact h2.1
    · intro hmem
      rw [hKdef, SimpleGraph.edgeSet_deleteEdges] at hmem
      exact hmem.2 (Set.mem_singleton_iff.mpr rfl)
  rw [hsumH''] at hcost_le
  rw [hsumH']
  linarith

end AHU.PathProblems

set_option autoImplicit false in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected)
    (c : Sym2 V → ℝ) (F : SimpleGraph V) (hFG : F ≤ G) (hF : F.IsAcyclic)
    (hk : 1 < Nat.card F.ConnectedComponent) (V₁ : F.ConnectedComponent) (v w : V)
    (he : G.Adj v w) (heT : s(v, w) ∉ F.edgeSet)
    (hv : F.connectedComponentMk v = V₁) (hw : F.connectedComponentMk w ≠ V₁)
    (hmin : ∀ x y : V, G.Adj x y → s(x, y) ∉ F.edgeSet → F.connectedComponentMk x = V₁ →
      F.connectedComponentMk y ≠ V₁ → c s(v, w) ≤ c s(x, y)) :
    ∃ H : SimpleGraph V, AHU.PathProblems.IsSpanningTree G H ∧ F ≤ H ∧ H.Adj v w ∧
      ∀ H' : SimpleGraph V, AHU.PathProblems.IsSpanningTree G H' → F ≤ H' → AHU.PathProblems.edgeCost c H ≤ AHU.PathProblems.edgeCost c H' :=
  AHU.PathProblems.lemma_5_2 G hG c F hFG hF hk V₁ v w he heT hv hw hmin
