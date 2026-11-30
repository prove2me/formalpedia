-- Prove2me | solution 1 for MetricTSPSublinear.tour_ge_mst_add_edge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:13:28.813245+00:00
-- url     : https://prove2.me/submissions/8d88507a-b7d9-4514-a5a1-7fd25dbae577

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_3b.hex_3e.Thm_CombOpt_SpanningTree_isSpanningTree_iff_card

open CombOpt.SpanningTree

namespace TourEdgeAux

def wappend {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → G.Walk u v → G.Walk v w → G.Walk u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h p, q => .cons e h (wappend p q)

theorem wappend_edges {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → (p : G.Walk u v) →
    (q : G.Walk v w) → (wappend p q).edges = p.edges ++ q.edges
  | _, _, _, .nil _, q => rfl
  | _, _, _, .cons e h p, q => by
    show e :: (wappend p q).edges = e :: (p.edges ++ q.edges)
    rw [wappend_edges p q]

end TourEdgeAux

open TourEdgeAux in
theorem solution {n : ℕ} (hn : 1 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    DoublingMST.mstWeight d + d (π i) (π (finRotate n i)) ≤ MetricTSP.tourCost d π := by
  classical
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
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have core : ∀ π : Equiv.Perm (Fin (m + 1)),
      DoublingMST.mstWeight d + d (π (Fin.last m)) (π 0) ≤ MetricTSP.tourCost d π := by
    intro π
    -- the Hamiltonian path obtained by deleting the closing edge
    set T : Finset (Sym2 (Fin (m + 1))) :=
      Finset.univ.image (fun i : Fin m => s(π i.castSucc, π i.succ)) with hT
    have hmemT : ∀ i : Fin m, s(π i.castSucc, π i.succ) ∈ T :=
      fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hfrom0 : ∀ v : Fin (m + 1), ∃ q : (DoublingMST.completeGraph (m + 1)).Walk (π 0) (π v),
        ∀ e ∈ q.edges, e ∈ T := by
      intro v
      induction v using Fin.induction with
      | zero => exact ⟨CombOpt.SpanningTree.Graph.Walk.nil _, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
      | succ k ih =>
        obtain ⟨q, hq⟩ := ih
        refine ⟨wappend q (CombOpt.SpanningTree.Graph.Walk.cons (G := DoublingMST.completeGraph (m + 1))
          s(π k.castSucc, π k.succ) rfl (CombOpt.SpanningTree.Graph.Walk.nil _)), ?_⟩
        intro e he
        rw [wappend_edges] at he
        rcases List.mem_append.mp he with h | h
        · exact hq e h
        · simp [CombOpt.SpanningTree.Graph.Walk.edges] at h; rw [h]; exact hmemT k
    have hto0 : ∀ v : Fin (m + 1), ∃ q : (DoublingMST.completeGraph (m + 1)).Walk (π v) (π 0),
        ∀ e ∈ q.edges, e ∈ T := by
      intro v
      induction v using Fin.induction with
      | zero => exact ⟨CombOpt.SpanningTree.Graph.Walk.nil _, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
      | succ k ih =>
        obtain ⟨q, hq⟩ := ih
        refine ⟨CombOpt.SpanningTree.Graph.Walk.cons s(π k.castSucc, π k.succ) Sym2.eq_swap q, ?_⟩
        intro e he
        simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at he
        rcases he with h | h
        · rw [h]; exact hmemT k
        · exact hq e h
    have hconn : (DoublingMST.completeGraph (m + 1)).SpanConnected T := by
      intro u v
      have h1 := hto0 (π.symm u)
      have h2 := hfrom0 (π.symm v)
      rw [Equiv.apply_symm_apply] at h1 h2
      obtain ⟨q1, hq1⟩ := h1
      obtain ⟨q2, hq2⟩ := h2
      refine ⟨wappend q1 q2, fun e he => ?_⟩
      rw [wappend_edges] at he
      rcases List.mem_append.mp he with h | h
      · exact hq1 e h
      · exact hq2 e h
    have hinj : Function.Injective (fun i : Fin m => s(π i.castSucc, π i.succ)) := by
      intro i j hij
      simp only at hij
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective m (π.injective h1)
      · have := congrArg Fin.val (π.injective h1)
        have := congrArg Fin.val (π.injective h2)
        simp at *; omega
    have hTcard : (T.card : ℤ) = Fintype.card (Fin (m + 1)) - 1 := by
      rw [hT, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      push_cast; ring
    have hTsp : (DoublingMST.completeGraph (m + 1)).IsSpanningTree T :=
      (isSpanningTree_iff_card _ T hconn).mpr hTcard
    have hTw : DoublingMST.treeWeight d T = ∑ i : Fin m, d (π i.castSucc) (π i.succ) := by
      unfold DoublingMST.treeWeight
      rw [hT, Finset.sum_image (fun i _ j _ h => hinj h)]
      simp only [hcmk]
    have hM : DoublingMST.mstWeight d ≤ ∑ i : Fin m, d (π i.castSucc) (π i.succ) := by
      unfold DoublingMST.mstWeight
      rw [← hTw]
      refine csInf_le ⟨0, ?_⟩ ⟨T, hTsp, rfl⟩
      rintro w ⟨T', _, rfl⟩
      exact Finset.sum_nonneg (fun e _ => hc0 e)
    have hsplit : MetricTSP.tourCost d π =
        ∑ i : Fin m, d (π i.castSucc) (π i.succ) + d (π (Fin.last m)) (π 0) := by
      unfold MetricTSP.tourCost
      rw [Fin.sum_univ_castSucc, finRotate_last]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 2
      exact Fin.ext (by rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]; simp)
    rw [hsplit]
    linarith
  set c : Fin (m + 1) := i + 1 with hc
  set π' : Equiv.Perm (Fin (m + 1)) := (Equiv.addRight c).trans π with hπ'
  have hcost : MetricTSP.tourCost d π' = MetricTSP.tourCost d π := by
    unfold MetricTSP.tourCost
    rw [← Equiv.sum_comp (Equiv.addRight c) (fun k => d (π k) (π (finRotate (m + 1) k)))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hπ', Equiv.trans_apply, Equiv.coe_addRight, finRotate_apply]
    rw [add_right_comm]
  have hl : π' (Fin.last m) = π i := by
    simp only [hπ', Equiv.trans_apply, Equiv.coe_addRight, hc]
    rw [← add_assoc, add_comm (Fin.last m) i, add_assoc, Fin.last_add_one, add_zero]
  have h0 : π' 0 = π (finRotate (m + 1) i) := by
    simp only [hπ', Equiv.trans_apply, Equiv.coe_addRight, hc, zero_add, finRotate_apply]
  have := core π'
  rw [hl, h0, hcost] at this
  exact this
