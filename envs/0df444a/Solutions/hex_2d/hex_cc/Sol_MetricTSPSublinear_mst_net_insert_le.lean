-- Prove2me | solution 1 for MetricTSPSublinear.mst_net_insert_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:30:01.06414+00:00
-- url     : https://prove2.me/submissions/66b14fe8-575f-49cd-ad90-0c6605bb673a

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_3b.hex_3e.Thm_CombOpt_SpanningTree_isSpanningTree_iff_card

open CombOpt.SpanningTree

namespace MstNetAux

def wappend {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → G.Walk u v → G.Walk v w → G.Walk u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h p, q => .cons e h (wappend p q)

theorem wappend_edges {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → (p : G.Walk u v) →
    (q : G.Walk v w) → (wappend p q).edges = p.edges ++ q.edges
  | _, _, _, .nil _, q => rfl
  | _, _, _, .cons e h p, q => by
    show e :: (wappend p q).edges = e :: (p.edges ++ q.edges)
    rw [wappend_edges p q]

theorem walk_map {m n : ℕ} (ι : Fin m → Fin n) (T : Finset (Sym2 (Fin m))) :
    {a b : Fin m} → (p : (DoublingMST.completeGraph m).Walk a b) → (∀ e ∈ p.edges, e ∈ T) →
      ∃ q : (DoublingMST.completeGraph n).Walk (ι a) (ι b), ∀ e ∈ q.edges, e ∈ T.image (Sym2.map ι)
  | _, _, .nil _, _ => ⟨.nil _, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
  | _, _, .cons (u := u) (v := v) e h p, hp => by
    obtain ⟨q, hq⟩ := walk_map ι T p (fun e' he' => hp e' (by
      simp [CombOpt.SpanningTree.Graph.Walk.edges, he']))
    have he : e = s(u, v) := h
    refine ⟨.cons (Sym2.map ι e) (by show Sym2.map ι e = s(ι u, ι v); rw [he]; rfl) q, ?_⟩
    intro e' he'
    simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at he'
    rcases he' with rfl | h'
    · exact Finset.mem_image_of_mem _ (hp e (by simp [CombOpt.SpanningTree.Graph.Walk.edges]))
    · exact hq e' h'

end MstNetAux

open MstNetAux in
theorem solution {n m : ℕ} (hm : 1 ≤ m) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι : Fin m → Fin n) (hι : Function.Injective ι) (ρ : Fin n → Fin m) :
    DoublingMST.mstWeight d ≤ DoublingMST.mstWeight (fun i j => d (ι i) (ι j)) +
      ∑ v ∈ Finset.univ.filter (fun v => v ∉ Set.range ι), d v (ι (ρ v)) := by
  classical
  set R := ∑ v ∈ Finset.univ.filter (fun v => v ∉ Set.range ι), d v (ι (ρ v)) with hR
  haveI : Nonempty (Fin n) := ⟨ι ⟨0, by omega⟩⟩
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hnn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  have hcmk : ∀ u v, DoublingMST.edgeCost d s(u, v) = d u v := by
    intro u v
    show min (d u v) (d v u) = d u v
    rw [hd.2.1 v u, min_self]
  have hc0 : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ a b => rw [hcmk]; exact hnn a b
  -- a spanning tree of the net exists (a path)
  have hex : ∃ T : Finset (Sym2 (Fin m)), (DoublingMST.completeGraph m).IsSpanningTree T := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    set T : Finset (Sym2 (Fin (k + 1))) := Finset.univ.image (fun i : Fin k => s(i.castSucc, i.succ))
      with hT
    have hmemT : ∀ i : Fin k, s(i.castSucc, i.succ) ∈ T :=
      fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hfrom0 : ∀ v : Fin (k + 1), ∃ q : (DoublingMST.completeGraph (k + 1)).Walk 0 v,
        ∀ e ∈ q.edges, e ∈ T := by
      intro v
      induction v using Fin.induction with
      | zero => exact ⟨CombOpt.SpanningTree.Graph.Walk.nil 0, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
      | succ j ih =>
        obtain ⟨q, hq⟩ := ih
        refine ⟨wappend q (CombOpt.SpanningTree.Graph.Walk.cons (G := DoublingMST.completeGraph (k + 1))
          s(j.castSucc, j.succ) rfl (CombOpt.SpanningTree.Graph.Walk.nil _)), ?_⟩
        intro e he
        rw [wappend_edges] at he
        rcases List.mem_append.mp he with h | h
        · exact hq e h
        · simp [CombOpt.SpanningTree.Graph.Walk.edges] at h; rw [h]; exact hmemT j
    have hto0 : ∀ v : Fin (k + 1), ∃ q : (DoublingMST.completeGraph (k + 1)).Walk v 0,
        ∀ e ∈ q.edges, e ∈ T := by
      intro v
      induction v using Fin.induction with
      | zero => exact ⟨CombOpt.SpanningTree.Graph.Walk.nil 0, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
      | succ j ih =>
        obtain ⟨q, hq⟩ := ih
        refine ⟨CombOpt.SpanningTree.Graph.Walk.cons s(j.castSucc, j.succ) Sym2.eq_swap q, ?_⟩
        intro e he
        simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at he
        rcases he with h | h
        · rw [h]; exact hmemT j
        · exact hq e h
    have hconn : (DoublingMST.completeGraph (k + 1)).SpanConnected T := by
      intro u v
      obtain ⟨q1, hq1⟩ := hto0 u
      obtain ⟨q2, hq2⟩ := hfrom0 v
      refine ⟨wappend q1 q2, fun e he => ?_⟩
      rw [wappend_edges] at he
      rcases List.mem_append.mp he with h | h
      · exact hq1 e h
      · exact hq2 e h
    have hTcard : (T.card : ℤ) = Fintype.card (Fin (k + 1)) - 1 := by
      rw [hT, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      · push_cast; ring
      · intro i j hij
        simp only at hij
        rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.castSucc_injective k h1
        · have := congrArg Fin.val h1
          have := congrArg Fin.val h2
          simp at *; omega
    exact ⟨T, (isSpanningTree_iff_card _ T hconn).mpr hTcard⟩
  -- the extension of a net tree
  have key : ∀ T : Finset (Sym2 (Fin m)), (DoublingMST.completeGraph m).IsSpanningTree T →
      DoublingMST.mstWeight d ≤ DoublingMST.treeWeight (fun i j => d (ι i) (ι j)) T + R := by
    intro T hT
    set Out := Finset.univ.filter (fun v : Fin n => v ∉ Set.range ι) with hOut
    set E1 := T.image (Sym2.map ι) with hE1
    set E2 := Out.image (fun v => s(v, ι (ρ v))) with hE2
    have hdisj : Disjoint E1 E2 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨e0, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨v, hv, hve⟩ := Finset.mem_image.mp he2
      simp only [hOut, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      induction e0 with
      | _ a b =>
        rw [Sym2.map_mk] at hve
        rcases Sym2.eq_iff.mp hve with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hv ⟨a, h1.symm⟩
        · exact hv ⟨b, h2.symm⟩
    have hinj2 : Set.InjOn (fun v => s(v, ι (ρ v))) Out := by
      intro v hv v' hv' h
      simp only [hOut, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv hv'
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact absurd ⟨ρ v', h1.symm⟩ hv
    have hOutcard : (Out.card : ℤ) = n - m := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun v => v ∈ Set.range ι)
      have h2 : (Finset.univ.filter (fun v : Fin n => v ∈ Set.range ι)) = Finset.univ.image ι := by
        ext v; simp [Set.mem_range]
      rw [h2, Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin,
        Finset.card_univ, Fintype.card_fin] at h1
      rw [hOut]
      omega
    have hTcard := (isSpanningTree_iff_card _ T hT.1).mp hT
    rw [Fintype.card_fin] at hTcard
    have hcard : ((E1 ∪ E2).card : ℤ) = Fintype.card (Fin n) - 1 := by
      rw [Finset.card_union_of_disjoint hdisj, hE1, hE2,
        Finset.card_image_of_injective _ (Sym2.map.injective hι),
        Finset.card_image_of_injOn hinj2, Fintype.card_fin]
      push_cast
      rw [hTcard, hOutcard]; ring
    have to_net : ∀ u, ∃ a : Fin m, ∃ q : (DoublingMST.completeGraph n).Walk u (ι a),
        ∀ e ∈ q.edges, e ∈ E1 ∪ E2 := by
      intro u
      by_cases hu : u ∈ Set.range ι
      · obtain ⟨a, rfl⟩ := hu
        exact ⟨a, .nil _, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
      · refine ⟨ρ u, .cons s(u, ι (ρ u)) rfl (.nil _), ?_⟩
        intro e he
        simp [CombOpt.SpanningTree.Graph.Walk.edges] at he
        rw [he]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, by simp only [hOut, Finset.mem_filter, Finset.mem_univ, true_and]; exact hu, rfl⟩)
    have from_net : ∀ u, ∃ a : Fin m, ∃ q : (DoublingMST.completeGraph n).Walk (ι a) u,
        ∀ e ∈ q.edges, e ∈ E1 ∪ E2 := by
      intro u
      by_cases hu : u ∈ Set.range ι
      · obtain ⟨a, rfl⟩ := hu
        exact ⟨a, .nil _, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
      · refine ⟨ρ u, .cons s(u, ι (ρ u)) Sym2.eq_swap (.nil _), ?_⟩
        intro e he
        simp [CombOpt.SpanningTree.Graph.Walk.edges] at he
        rw [he]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, by simp only [hOut, Finset.mem_filter, Finset.mem_univ, true_and]; exact hu, rfl⟩)
    have hconn : (DoublingMST.completeGraph n).SpanConnected (E1 ∪ E2) := by
      intro u v
      obtain ⟨a, q1, hq1⟩ := to_net u
      obtain ⟨b, q2, hq2⟩ := from_net v
      obtain ⟨p, hp⟩ := hT.1 a b
      obtain ⟨q, hq⟩ := walk_map ι T p hp
      refine ⟨wappend q1 (wappend q q2), fun e he => ?_⟩
      rw [wappend_edges, wappend_edges] at he
      rcases List.mem_append.mp he with h | h
      · exact hq1 e h
      rcases List.mem_append.mp h with h | h
      · exact Finset.mem_union_left _ (hq e h)
      · exact hq2 e h
    have hsp : (DoublingMST.completeGraph n).IsSpanningTree (E1 ∪ E2) :=
      (isSpanningTree_iff_card _ _ hconn).mpr hcard
    have hw : DoublingMST.treeWeight d (E1 ∪ E2) =
        DoublingMST.treeWeight (fun i j => d (ι i) (ι j)) T + R := by
      unfold DoublingMST.treeWeight
      rw [Finset.sum_union hdisj, hE1, hE2,
        Finset.sum_image (fun x _ y _ h => Sym2.map.injective hι h), Finset.sum_image hinj2]
      congr 1
      · refine Finset.sum_congr rfl (fun e _ => ?_)
        induction e with
        | _ a b => rfl
      · rw [hR]
        exact Finset.sum_congr rfl (fun v _ => hcmk _ _)
    rw [← hw]
    refine csInf_le ⟨0, ?_⟩ ⟨_, hsp, rfl⟩
    rintro w ⟨T', _, rfl⟩
    exact Finset.sum_nonneg (fun e _ => hc0 e)
  rw [← sub_le_iff_le_add]
  conv_rhs => unfold DoublingMST.mstWeight
  obtain ⟨T0, hT0⟩ := hex
  refine le_csInf ⟨_, T0, hT0, rfl⟩ ?_
  rintro w ⟨T, hT, rfl⟩
  have := key T hT
  linarith
