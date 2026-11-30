-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.hard_hdfpa_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:07:31.10806+00:00
-- url     : https://prove2.me/submissions/77160086-5101-43ae-945e-a95f5166895a

import Definitions.hex_92.hex_9c.Def_CorrelatedAuctionComplexity_Main_GeneralizedCircuit
import Definitions.hex_95.hex_73.Def_CorrelatedAuctionComplexity_Main_AuctionTransforms
import Theorems.hex_87.hex_8c.Thm_CorrelatedAuctionComplexity_Main_copy_gadget_correct
import Theorems.hex_3d.hex_17.Thm_CorrelatedAuctionComplexity_Main_sum_gadget_correct
import Theorems.hex_1a.hex_b4.Thm_CorrelatedAuctionComplexity_Main_not_gadget_correct

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main
namespace GA

theorem sum_fin_list {α : Type} (l : List α) (f : α → ℝ) (m : ℕ) (hm : m = l.length) :
    ∑ j : Fin m, (if h : j.val < l.length then f l[j.val] else 0) = (l.map f).sum := by
  subst hm
  rw [← Fin.sum_univ_fun_getElem]
  exact Finset.sum_congr rfl (fun j _ => by simp [j.isLt])

theorem occurs_split {N : Type} [Fintype N] [DecidableEq N] (H : HDFPA N) (G : Gadget N)
    (scale : ℝ) (P B Q : List (AuctionEdge N)) (hL : H.edges = P ++ B ++ Q)
    (hlen : B.length = G.auctions.length)
    (hB : ∀ j (hj : j < B.length), B[j].participants = (G.auctions[j]'(hlen ▸ hj)).participants ∧
      ((B[j].weight : ℚ) : ℝ) = ((G.auctions[j]'(hlen ▸ hj)).weight : ℝ) * scale)
    (haux : ∀ E ∈ P ++ Q, ∀ a ∈ G.auxiliaries, a ∉ E.participants) :
    ∃ ids, Occurs H G ids scale ∧
      (∀ f : AuctionEdge N → ℝ, ∑ e ∈ gadgetEdges H G ids, f (H.edge e) = (B.map f).sum) ∧
      (∀ f : AuctionEdge N → ℝ, ∑ e ∈ Finset.univ \ gadgetEdges H G ids, f (H.edge e) =
        (P.map f).sum + (Q.map f).sum) := by
  obtain ⟨bids, value, edges⟩ := H
  simp only at hL
  subst hL
  let ids : Fin G.auctions.length → Fin (P ++ B ++ Q).length :=
    fun j => ⟨P.length + j.val, by simp; omega⟩
  have hinj : Function.Injective ids := by
    intro a b h
    simp only [ids, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  have hget : ∀ j : Fin G.auctions.length, (P ++ B ++ Q)[(ids j).val] = B[j.val]'(by omega) := by
    intro j
    simp only [ids]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    congr 1; omega
  have hgad : ∀ f : AuctionEdge N → ℝ, ∑ e ∈ gadgetEdges ⟨bids, value, P ++ B ++ Q⟩ G ids,
      f (HDFPA.edge ⟨bids, value, P ++ B ++ Q⟩ e) = (B.map f).sum := by
    intro f
    unfold gadgetEdges
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    rw [← sum_fin_list B f G.auctions.length hlen.symm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [HDFPA.edge]
    rw [dif_pos (by omega)]
    exact congrArg f (hget j)
  refine ⟨ids, ⟨hinj, fun j => ?_, ?_⟩, hgad, fun f => ?_⟩
  · simp only [HDFPA.edge, Fin.getElem_fin]
    rw [hget j]
    exact hB j.val (by omega)
  · intro e he a ha hmem
    simp only [Set.mem_range, not_exists] at he
    have hcase : e.val < P.length ∨ P.length + B.length ≤ e.val := by
      by_contra hc
      push Not at hc
      exact he ⟨e.val - P.length, by omega⟩ (Fin.ext (by simp [ids]; omega))
    simp only [HDFPA.edge, Fin.getElem_fin] at hmem
    rcases hcase with hc | hc
    · have : (P ++ B ++ Q)[e.val] = P[e.val] := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hc]
      rw [this] at hmem
      exact haux _ (List.mem_append_left _ (List.getElem_mem _)) a ha hmem
    · have : (P ++ B ++ Q)[e.val] = Q[e.val - (P.length + B.length)]'(by
          have := e.isLt; simp at this; omega) := by
        rw [List.getElem_append_right (by simp; omega)]
        congr 1; simp
      rw [this] at hmem
      exact haux _ (List.mem_append_right _ (List.getElem_mem _)) a ha hmem
  · have htot : ∑ e, f (HDFPA.edge ⟨bids, value, P ++ B ++ Q⟩ e) =
        ((P ++ B ++ Q).map f).sum := by
      simp only [HDFPA.edge]
      exact Fin.sum_univ_fun_getElem _ f
    have := Finset.sum_sdiff (s₁ := gadgetEdges ⟨bids, value, P ++ B ++ Q⟩ G ids)
      (s₂ := Finset.univ) (f := fun e => f (HDFPA.edge ⟨bids, value, P ++ B ++ Q⟩ e))
      (Finset.subset_univ _)
    rw [htot, hgad] at this
    simp only [List.map_append, List.sum_append] at this
    linarith

theorem flatMap_split {α : Type} {n : ℕ} (F : Fin n → List α) (i : Fin n) :
    (List.finRange n).flatMap F = ((List.finRange n).take i).flatMap F ++ F i ++
      ((List.finRange n).drop (i.val+1)).flatMap F := by
  conv_lhs => rw [← List.take_append_drop i.val (List.finRange n)]
  rw [List.drop_eq_getElem_cons (by simp)]
  simp [List.flatMap_append, List.getElem_finRange]

theorem mem_take_ne {n : ℕ} (i x : Fin n) (hx : x ∈ (List.finRange n).take i.val) : x ≠ i := by
  rintro rfl
  obtain ⟨k, hk, hkx⟩ := List.mem_take_iff_getElem.1 hx
  rw [List.getElem_finRange] at hkx
  have := congrArg Fin.val hkx
  simp at this hk
  omega

theorem mem_drop_ne {n : ℕ} (i x : Fin n) (hx : x ∈ (List.finRange n).drop (i.val+1)) : x ≠ i := by
  rintro rfl
  obtain ⟨k, hk, hkx⟩ := List.mem_drop_iff_getElem.1 hx
  rw [List.getElem_finRange] at hkx
  have := congrArg Fin.val hkx
  simp at this
  omega

end GA
end CorrelatedAuctionComplexity.Main

namespace CorrelatedAuctionComplexity.Main
namespace GA
open GeneralizedCircuit

variable (C : GeneralizedCircuit)

theorem gateAuctions_sum (g : Fin C.gates.length) (u v w : Fin C.n)
    (hg : C.gates[g] = .sum u v w) :
    ∃ (h0 : 0 < (C.gates[g]).auxCount) (hz : ∀ j : Fin 6, j.val + 1 < (C.gates[g]).auxCount),
      C.gateAuctions g = (sumGadget (C.inputBidder u) (C.inputBidder v) (C.outputBidder w)
        (.inr (.inr ⟨g, ⟨0, h0⟩⟩)) (fun j => .inr (.inr ⟨g, ⟨j.val + 1, hz j⟩⟩))).auctions := by
  refine ⟨by rw [hg]; simp [Gate.auxCount], fun j => by rw [hg]; simp [Gate.auxCount]; omega, ?_⟩
  unfold gateAuctions
  split
  · rename_i u' v' w' heq
    rw [hg] at heq
    cases heq
    rfl
  · rename_i u' w' heq
    rw [hg] at heq
    cases heq

theorem gateAuctions_neg (g : Fin C.gates.length) (u w : Fin C.n)
    (hg : C.gates[g] = .neg u w) :
    ∃ (h0 : 0 < (C.gates[g]).auxCount) (hz : ∀ j : Fin 2, j.val + 1 < (C.gates[g]).auxCount),
      C.gateAuctions g = (notGadget (C.inputBidder u) (C.outputBidder w)
        (.inr (.inr ⟨g, ⟨0, h0⟩⟩)) (fun j => .inr (.inr ⟨g, ⟨j.val + 1, hz j⟩⟩))).auctions := by
  refine ⟨by rw [hg]; simp [Gate.auxCount], fun j => by rw [hg]; simp [Gate.auxCount]; omega, ?_⟩
  unfold gateAuctions
  split
  · rename_i u' v' w' heq
    rw [hg] at heq
    cases heq
  · rename_i u' w' heq
    rw [hg] at heq
    cases heq
    rfl

/-- The COPY block of node `u`. -/
def cb (u : Fin C.n) : List (AuctionEdge C.HardBidder) :=
  (copyGadget (C.outputBidder u) (C.inputBidder u) (C.copyHelper u) (C.copyAnchor u)).auctions.map
    fun e => ⟨e.participants, 40 * e.weight⟩

theorem edges_eq : C.hardHDFPA.edges =
    (List.finRange C.n).flatMap (cb C) ++ (List.finRange C.gates.length).flatMap C.gateAuctions := rfl

theorem copy_part (u : Fin C.n) (E : AuctionEdge C.HardBidder) (hE : E ∈ cb C u)
    (b : C.HardBidder) (hb : b ∈ E.participants) :
    b = C.outputBidder u ∨ b = C.inputBidder u ∨ ∃ j, b = .inr (.inl (u, j)) := by
  simp only [cb, copyGadget, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    simp [copyHelper, copyAnchor]

theorem gate_part (g : Fin C.gates.length) (E : AuctionEdge C.HardBidder)
    (hE : E ∈ C.gateAuctions g) (b : C.HardBidder) (hb : b ∈ E.participants) :
    (∃ u ∈ (C.gates[g]).inputs, b = C.inputBidder u) ∨ b = C.outputBidder (C.gates[g]).output ∨
      ∃ j, b = .inr (.inr ⟨g, j⟩) := by
  have key : ∀ G : Gate C.n, C.gates[g] = G →
      (∃ u ∈ G.inputs, b = C.inputBidder u) ∨ b = C.outputBidder G.output ∨
        ∃ j, b = .inr (.inr ⟨g, j⟩) := by
    intro G hG
    rcases G with ⟨u, v, w⟩ | ⟨u, w⟩
    · obtain ⟨h0, hz, he⟩ := gateAuctions_sum C g u v w hG
      rw [he] at hE
      simp only [sumGadget, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        simp [Gate.inputs, Gate.output]
    · obtain ⟨h0, hz, he⟩ := gateAuctions_neg C g u w hG
      rw [he] at hE
      simp only [notGadget, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl | rfl | rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        simp [Gate.inputs, Gate.output]
  exact key _ rfl

theorem mem_edges (E : AuctionEdge C.HardBidder) (hE : E ∈ C.hardHDFPA.edges) :
    (∃ u, E ∈ cb C u) ∨ ∃ g, E ∈ C.gateAuctions g := by
  rw [edges_eq] at hE
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hE
  exact hE

end GA
end CorrelatedAuctionComplexity.Main

namespace CorrelatedAuctionComplexity.Main
namespace GA
open GeneralizedCircuit

variable (C : GeneralizedCircuit)

theorem edge_prop (E : AuctionEdge C.HardBidder) (hE : E ∈ C.hardHDFPA.edges) :
    E.participants.Nonempty ∧ 0 < E.weight ∧ E.participants.card ≤ 4 := by
  rcases mem_edges C E hE with ⟨u, hu⟩ | ⟨g, hg⟩
  · simp only [cb, copyGadget, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by simp, by norm_num, ?_⟩ <;>
      first
      | exact (Finset.card_le_four).trans (by norm_num)
      | exact (Finset.card_le_three).trans (by norm_num)
      | exact (Finset.card_le_two).trans (by norm_num)
      | simp
  · rcases hG : C.gates[g] with ⟨u, v, w⟩ | ⟨u, w⟩
    · obtain ⟨h0, hz, he⟩ := gateAuctions_sum C g u v w hG
      rw [he] at hg
      simp only [sumGadget, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨by simp, by norm_num, ?_⟩ <;>
        first
        | exact (Finset.card_le_four).trans (by norm_num)
        | exact (Finset.card_le_three).trans (by norm_num)
        | exact (Finset.card_le_two).trans (by norm_num)
        | simp
    · obtain ⟨h0, hz, he⟩ := gateAuctions_neg C g u w hG
      rw [he] at hg
      simp only [notGadget, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨by simp, by norm_num, ?_⟩ <;>
        first
        | exact (Finset.card_le_four).trans (by norm_num)
        | exact (Finset.card_le_three).trans (by norm_num)
        | exact (Finset.card_le_two).trans (by norm_num)
        | simp

theorem cb_sub (u : Fin C.n) : ∀ E ∈ cb C u, E ∈ C.hardHDFPA.edges := by
  intro E hE
  rw [edges_eq]
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨u, List.mem_finRange u, hE⟩)

theorem gate_sub (g : Fin C.gates.length) : ∀ E ∈ C.gateAuctions g, E ∈ C.hardHDFPA.edges := by
  intro E hE
  rw [edges_eq]
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨g, List.mem_finRange g, hE⟩)

theorem covered (i : C.HardBidder) : ∃ E ∈ C.hardHDFPA.edges, i ∈ E.participants := by
  rcases i with ⟨u, b⟩ | ⟨u, j⟩ | ⟨g, j⟩
  · cases b
    · exact ⟨_, cb_sub C u ⟨{C.inputBidder u}, 40 * 9⟩ (by simp [cb, copyGadget]),
        by simp [inputBidder]⟩
    · exact ⟨_, cb_sub C u ⟨{C.outputBidder u}, 40 * 24⟩ (by simp [cb, copyGadget]),
        by simp [outputBidder]⟩
  · rcases j with ⟨j, hj⟩
    rcases j with _ | _ | _ | _ | j
    · exact ⟨_, cb_sub C u ⟨{C.copyHelper u}, 40 * 36⟩ (by simp [cb, copyGadget]),
        by simp [copyHelper]⟩
    · exact ⟨_, cb_sub C u ⟨{C.outputBidder u, C.copyHelper u, C.copyAnchor u 0}, 40 * 12⟩
        (by simp [cb, copyGadget]), by simp [copyAnchor]⟩
    · exact ⟨_, cb_sub C u ⟨{C.inputBidder u, C.copyHelper u, C.copyAnchor u 1,
        C.copyAnchor u 2}, 40 * 16⟩ (by simp [cb, copyGadget]), by simp [copyAnchor]⟩
    · exact ⟨_, cb_sub C u ⟨{C.inputBidder u, C.copyHelper u, C.copyAnchor u 1,
        C.copyAnchor u 2}, 40 * 16⟩ (by simp [cb, copyGadget]), by simp [copyAnchor]⟩
    · omega
  · rcases j with ⟨j, hj⟩
    have key : ∀ G : Gate C.n, C.gates[g] = G →
        ∃ E ∈ C.hardHDFPA.edges, (Sum.inr (Sum.inr ⟨g, ⟨j, hj⟩⟩) : C.HardBidder) ∈ E.participants := by
      intro G hG
      rcases G with ⟨u, v, w⟩ | ⟨u, w⟩
      · obtain ⟨h0, hz, he⟩ := gateAuctions_sum C g u v w hG
        have hj' : j < 7 := by simp only [hG, Gate.auxCount] at hj; omega
        have cov : ∀ k (hk : k < 6), (Sum.inr (Sum.inr ⟨g, ⟨j, hj⟩⟩) : C.HardBidder) ∈
            ((sumGadget (C.inputBidder u) (C.inputBidder v) (C.outputBidder w)
              (.inr (.inr ⟨g, ⟨0, h0⟩⟩)) (fun j => .inr (.inr ⟨g, ⟨j.val + 1, hz j⟩⟩))).auctions[k]'
              (by simp [sumGadget]; omega)).participants →
            ∃ E ∈ C.hardHDFPA.edges, (Sum.inr (Sum.inr ⟨g, ⟨j, hj⟩⟩) : C.HardBidder) ∈ E.participants :=
          fun k hk hm => ⟨_, gate_sub C g _ (by rw [he]; exact List.getElem_mem _), hm⟩
        interval_cases j
        · exact cov 4 (by omega) (by simp [sumGadget])
        · exact cov 0 (by omega) (by simp [sumGadget])
        · exact cov 0 (by omega) (by simp [sumGadget])
        · exact cov 1 (by omega) (by simp [sumGadget])
        · exact cov 1 (by omega) (by simp [sumGadget])
        · exact cov 3 (by omega) (by simp [sumGadget])
        · exact cov 3 (by omega) (by simp [sumGadget])
      · obtain ⟨h0, hz, he⟩ := gateAuctions_neg C g u w hG
        have hj' : j < 3 := by simp only [hG, Gate.auxCount] at hj; omega
        have cov : ∀ k (hk : k < 5), (Sum.inr (Sum.inr ⟨g, ⟨j, hj⟩⟩) : C.HardBidder) ∈
            ((notGadget (C.inputBidder u) (C.outputBidder w)
              (.inr (.inr ⟨g, ⟨0, h0⟩⟩)) (fun j => .inr (.inr ⟨g, ⟨j.val + 1, hz j⟩⟩))).auctions[k]'
              (by simp [notGadget]; omega)).participants →
            ∃ E ∈ C.hardHDFPA.edges, (Sum.inr (Sum.inr ⟨g, ⟨j, hj⟩⟩) : C.HardBidder) ∈ E.participants :=
          fun k hk hm => ⟨_, gate_sub C g _ (by rw [he]; exact List.getElem_mem _), hm⟩
        interval_cases j
        · exact cov 3 (by omega) (by simp [notGadget])
        · exact cov 2 (by omega) (by simp [notGadget])
        · exact cov 2 (by omega) (by simp [notGadget])
    exact key _ rfl

theorem hard_family_GA (hn : 0 < C.n) : HardFamily C.hardHDFPA := by
  refine ⟨⟨⟨.inl (⟨0, hn⟩, true)⟩, by simp [hardHDFPA], ?_, ?_, ?_, covered C⟩, rfl, ?_, ?_⟩
  · intro b hb
    simp only [hardHDFPA, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> norm_num
  · intro i
    rcases i with ⟨u, b⟩ | ⟨u, j⟩ | ⟨g, j⟩ <;> simp only [hardHDFPA] <;> split_ifs <;> norm_num
  · intro E hE
    exact ⟨(edge_prop C E hE).1, (edge_prop C E hE).2.1⟩
  · intro i
    rcases i with ⟨u, b⟩ | ⟨u, j⟩ | ⟨g, j⟩ <;> simp only [hardHDFPA] <;> split_ifs <;> simp
  · intro E hE
    exact (edge_prop C E hE).2.2

end GA
end CorrelatedAuctionComplexity.Main

namespace CorrelatedAuctionComplexity.Main
namespace GA
open GeneralizedCircuit

theorem fsum_flatMap {α β : Type} (L : List α) (F : α → List β) (f : β → ℝ) :
    ((L.flatMap F).map f).sum = (L.map fun x => ((F x).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]

variable (C : GeneralizedCircuit)

/-- Block sums. -/
noncomputable def CB (f : AuctionEdge C.HardBidder → ℝ) (u : Fin C.n) : ℝ := ((cb C u).map f).sum
noncomputable def GB (f : AuctionEdge C.HardBidder → ℝ) (g : Fin C.gates.length) : ℝ :=
  ((C.gateAuctions g).map f).sum

theorem total_eq (f : AuctionEdge C.HardBidder → ℝ) :
    ∑ e : Fin C.hardHDFPA.edges.length, f (C.hardHDFPA.edge e) =
      ∑ u, CB C f u + ∑ g, GB C f g := by
  have h1 : ∑ e : Fin C.hardHDFPA.edges.length, f (C.hardHDFPA.edge e) =
      (C.hardHDFPA.edges.map f).sum := by
    rw [← Fin.sum_univ_fun_getElem]
    rfl
  rw [h1, edges_eq, List.map_append, List.sum_append, fsum_flatMap, fsum_flatMap,
    Fin.sum_univ_def, Fin.sum_univ_def]
  rfl

theorem aux_copy (u : Fin C.n) (a : C.HardBidder)
    (ha : a ∈ (copyGadget (C.outputBidder u) (C.inputBidder u) (C.copyHelper u)
      (C.copyAnchor u)).auxiliaries) : ∃ k, a = .inr (.inl (u, k)) := by
  simp only [copyGadget, List.mem_cons, List.mem_ofFn] at ha
  rcases ha with rfl | ⟨i, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem copy_occ (u : Fin C.n) : ∃ ids, Occurs C.hardHDFPA
    (copyGadget (C.outputBidder u) (C.inputBidder u) (C.copyHelper u) (C.copyAnchor u)) ids 40 ∧
    ∀ f : AuctionEdge C.HardBidder → ℝ, ∑ e ∈ gadgetEdges C.hardHDFPA
      (copyGadget (C.outputBidder u) (C.inputBidder u) (C.copyHelper u) (C.copyAnchor u)) ids,
        f (C.hardHDFPA.edge e) = CB C f u := by
  obtain ⟨ids, hocc, hsum, -⟩ := occurs_split C.hardHDFPA
    (copyGadget (C.outputBidder u) (C.inputBidder u) (C.copyHelper u) (C.copyAnchor u)) 40
    (((List.finRange C.n).take u).flatMap (cb C)) (cb C u)
    (((List.finRange C.n).drop (u.val + 1)).flatMap (cb C) ++
      (List.finRange C.gates.length).flatMap C.gateAuctions)
    (by rw [edges_eq, flatMap_split (cb C) u]; simp only [List.append_assoc])
    (by simp [cb])
    (by
      intro j hj
      simp only [cb, List.getElem_map]
      refine ⟨trivial, ?_⟩
      push_cast; ring)
    (by
      intro E hE a ha hmem
      obtain ⟨k, rfl⟩ := aux_copy C u a ha
      simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hE
      rcases hE with ⟨u', hu', hE⟩ | ⟨u', hu', hE⟩ | ⟨g, hE⟩
      · have hne := mem_take_ne u u' hu'
        rcases copy_part C u' E hE _ hmem with h | h | ⟨j, h⟩ <;>
          simp_all [outputBidder, inputBidder]
      · have hne := mem_drop_ne u u' hu'
        rcases copy_part C u' E hE _ hmem with h | h | ⟨j, h⟩ <;>
          simp_all [outputBidder, inputBidder]
      · rcases gate_part C g E hE _ hmem with ⟨w, -, h⟩ | h | ⟨j, h⟩ <;>
          simp_all [outputBidder, inputBidder])
  exact ⟨ids, hocc, hsum⟩

theorem gate_occ (g : Fin C.gates.length) (G : Gadget C.HardBidder)
    (he : C.gateAuctions g = G.auctions)
    (haux0 : ∀ a ∈ G.auxiliaries, ∃ j, a = .inr (.inr ⟨g, j⟩)) :
    ∃ ids, Occurs C.hardHDFPA G ids 1 ∧
    ∀ f : AuctionEdge C.HardBidder → ℝ, ∑ e ∈ gadgetEdges C.hardHDFPA G ids,
        f (C.hardHDFPA.edge e) = GB C f g := by
  obtain ⟨ids, hocc, hsum, -⟩ := occurs_split C.hardHDFPA G 1
    ((List.finRange C.n).flatMap (cb C) ++ ((List.finRange C.gates.length).take g).flatMap C.gateAuctions)
    G.auctions
    (((List.finRange C.gates.length).drop (g.val + 1)).flatMap C.gateAuctions)
    (by rw [edges_eq, flatMap_split C.gateAuctions g, he]; simp only [List.append_assoc])
    rfl
    (by intro j hj; simp)
    (by
      intro E hE a ha hmem
      obtain ⟨k, rfl⟩ := haux0 a ha
      simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hE
      rcases hE with (⟨u', hE⟩ | ⟨g', hg', hE⟩) | ⟨g', hg', hE⟩
      · rcases copy_part C u' E hE _ hmem with h | h | ⟨j, h⟩ <;>
          simp_all [outputBidder, inputBidder]
      · have hne := mem_take_ne g g' hg'
        rcases gate_part C g' E hE _ hmem with ⟨w, -, h⟩ | h | ⟨j, h⟩
        · simp [inputBidder] at h
        · simp [outputBidder] at h
        · simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at h
          exact hne h.1.symm
      · have hne := mem_drop_ne g g' hg'
        rcases gate_part C g' E hE _ hmem with ⟨w, -, h⟩ | h | ⟨j, h⟩
        · simp [inputBidder] at h
        · simp [outputBidder] at h
        · simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at h
          exact hne h.1.symm)
  refine ⟨ids, hocc, fun f => ?_⟩
  rw [hsum f, GB, he]

end GA
end CorrelatedAuctionComplexity.Main

namespace CorrelatedAuctionComplexity.Main
namespace GA
open GeneralizedCircuit

variable (C : GeneralizedCircuit)

noncomputable def fD (p : C.HardBidder → ℝ) (i : C.HardBidder) (E : AuctionEdge C.HardBidder) : ℝ :=
  (E.weight : ℝ) * expectation
    (deviation (fun (j : C.HardBidder) (a : Bool) => if a then p j else 1 - p j) i true)
    (fun b => (singlePayoff E.participants C.hardHDFPA.value (fun j => if b j then 1 else 0) i : ℝ)) -
  (E.weight : ℝ) * expectation
    (deviation (fun (j : C.HardBidder) (a : Bool) => if a then p j else 1 - p j) i false)
    (fun b => (singlePayoff E.participants C.hardHDFPA.value (fun j => if b j then 1 else 0) i : ℝ))

noncomputable def fW (i : C.HardBidder) (E : AuctionEdge C.HardBidder) : ℝ :=
  if i ∈ E.participants then (E.weight : ℝ) else 0

theorem delta_eq (p : C.HardBidder → ℝ) (R : Finset (Fin C.hardHDFPA.edges.length))
    (i : C.HardBidder) : C.hardHDFPA.delta p R i = ∑ e ∈ R, fD C p i (C.hardHDFPA.edge e) := rfl

theorem incident_eq (i : C.HardBidder) :
    C.hardHDFPA.incidentWeight i = ∑ e, fW C i (C.hardHDFPA.edge e) := rfl

theorem fD_zero (p : C.HardBidder → ℝ) (i : C.HardBidder) (E : AuctionEdge C.HardBidder)
    (hi : i ∉ E.participants) : fD C p i E = 0 := by
  simp [fD, singlePayoff, hi, expectation]

theorem fW_zero (i : C.HardBidder) (E : AuctionEdge C.HardBidder)
    (hi : i ∉ E.participants) : fW C i E = 0 := by
  simp [fW, hi]

theorem blk_zero (L : List (AuctionEdge C.HardBidder)) (f : AuctionEdge C.HardBidder → ℝ)
    (hf : ∀ E ∈ L, f E = 0) : (L.map f).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hx
  exact hf E hE

/-- Input bidder `x_u` does not occur in other COPY blocks. -/
theorem x_not_cb (u u' : Fin C.n) (hne : u' ≠ u) :
    ∀ E ∈ cb C u', C.inputBidder u ∉ E.participants := by
  intro E hE hm
  rcases copy_part C u' E hE _ hm with h | h | ⟨j, h⟩ <;> simp_all [outputBidder, inputBidder]

/-- Output bidder `y_w` does not occur in other COPY blocks. -/
theorem y_not_cb (u u' : Fin C.n) (hne : u' ≠ u) :
    ∀ E ∈ cb C u', C.outputBidder u ∉ E.participants := by
  intro E hE hm
  rcases copy_part C u' E hE _ hm with h | h | ⟨j, h⟩ <;> simp_all [outputBidder, inputBidder]

theorem x_not_gate (u : Fin C.n) (g : Fin C.gates.length) (hu : u ∉ (C.gates[g]).inputs) :
    ∀ E ∈ C.gateAuctions g, C.inputBidder u ∉ E.participants := by
  intro E hE hm
  rcases gate_part C g E hE _ hm with ⟨w, hw, h⟩ | h | ⟨j, h⟩
  · simp only [inputBidder, Sum.inl.injEq, Prod.mk.injEq, and_true] at h
    exact hu (h ▸ hw)
  · simp [inputBidder, outputBidder] at h
  · simp [inputBidder] at h

theorem y_not_gate (hC : C.WellFormed) (g g' : Fin C.gates.length) (hne : g' ≠ g) :
    ∀ E ∈ C.gateAuctions g', C.outputBidder (C.gates[g]).output ∉ E.participants := by
  intro E hE hm
  rcases gate_part C g' E hE _ hm with ⟨w, hw, h⟩ | h | ⟨j, h⟩
  · simp [inputBidder, outputBidder] at h
  · simp only [outputBidder, Sum.inl.injEq, Prod.mk.injEq, and_true] at h
    apply hne
    have hnd := hC.2.1
    have h1 : (C.gates.map Gate.output)[g'.val]'(by simp) =
        (C.gates.map Gate.output)[g.val]'(by simp) := by
      simp only [List.getElem_map]; exact h.symm
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h1)
  · simp [outputBidder] at h

theorem count_sum (u : Fin C.n) (l : List (Gate C.n)) :
    (l.map fun G => if u ∈ G.inputs then (8 : ℝ) else 0).sum =
      8 * (l.filter fun G => u ∈ G.inputs).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : u ∈ a.inputs
    · simp [h, ih]; ring
    · simp [h, ih]

theorem gb_x (u : Fin C.n) (g : Fin C.gates.length) :
    GB C (fW C (C.inputBidder u)) g ≤ if u ∈ (C.gates[g]).inputs then 8 else 0 := by
  by_cases hu : u ∈ (C.gates[g]).inputs
  · rw [if_pos hu]
    have key : ∀ G : Gate C.n, C.gates[g] = G → GB C (fW C (C.inputBidder u)) g ≤ 8 := by
      intro G hG
      rcases G with ⟨u₁, v₁, w₁⟩ | ⟨u₁, w₁⟩
      · obtain ⟨h0, hz, he⟩ := gateAuctions_sum C g u₁ v₁ w₁ hG
        rw [GB, he]
        simp [sumGadget, fW, inputBidder, outputBidder]
        split_ifs <;> norm_num
      · obtain ⟨h0, hz, he⟩ := gateAuctions_neg C g u₁ w₁ hG
        rw [GB, he]
        simp [notGadget, fW, inputBidder, outputBidder]
        split_ifs <;> norm_num
    exact key _ rfl
  · rw [if_neg hu, GB, blk_zero C _ _ (fun E hE => fW_zero C _ E (x_not_gate C u g hu E hE))]

theorem hout_bound (hB : C.BoundedInput) (u : Fin C.n) :
    ∑ u', CB C (fW C (C.inputBidder u)) u' + ∑ g, GB C (fW C (C.inputBidder u)) g -
      CB C (fW C (C.inputBidder u)) u ≤ 16 := by
  have h1 : ∑ u', CB C (fW C (C.inputBidder u)) u' = CB C (fW C (C.inputBidder u)) u := by
    apply Finset.sum_eq_single u
    · intro u' _ hne
      exact blk_zero C _ _ (fun E hE => fW_zero C _ E (x_not_cb C u u' hne E hE))
    · simp
  have h2 : ∑ g, GB C (fW C (C.inputBidder u)) g ≤
      ∑ g : Fin C.gates.length, if u ∈ (C.gates[g]).inputs then (8 : ℝ) else 0 :=
    Finset.sum_le_sum (fun g _ => gb_x C u g)
  have h3 : ∑ g : Fin C.gates.length, (if u ∈ (C.gates[g]).inputs then (8 : ℝ) else 0) =
      8 * (C.gates.filter fun G => u ∈ G.inputs).length := by
    rw [← count_sum C u C.gates, ← Fin.sum_univ_fun_getElem C.gates
      (fun G => if u ∈ G.inputs then (8 : ℝ) else 0)]
    rfl
  have h4 : ((C.gates.filter fun G => u ∈ G.inputs).length : ℝ) ≤ 2 := by
    exact_mod_cast hB u
  linarith

end GA
end CorrelatedAuctionComplexity.Main

namespace CorrelatedAuctionComplexity.Main
namespace GA
open GeneralizedCircuit

variable (C : GeneralizedCircuit)

theorem copy_roles (u : Fin C.n) : CopyRoles C.hardHDFPA (C.outputBidder u) (C.inputBidder u)
    (C.copyHelper u) (C.copyAnchor u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [List.ofFn_succ, outputBidder, inputBidder, copyHelper, copyAnchor, Fin.ext_iff]
  · simp [hardHDFPA, outputBidder]
  · simp [hardHDFPA, inputBidder]
  · simp [hardHDFPA, copyHelper]
  · intro j; simp [hardHDFPA, copyAnchor]

theorem copy_apply (hC : C.WellFormed) (hB : C.BoundedInput) (hn : 0 < C.n) (u : Fin C.n)
    (p : C.HardBidder → ℝ) (hp : C.hardHDFPA.LegalBinary p) (η : ℝ) (hη : 0 ≤ η) :
    (C.hardHDFPA.IsNE η (C.hardHDFPA.binaryProfile p) →
      |p (C.inputBidder u) - p (C.outputBidder u)| ≤ 300 * η) ∧
      CB C (fD C p (C.outputBidder u)) u = 0 := by
  obtain ⟨ids, hocc, hsum⟩ := copy_occ C u
  have hout : (∑ e ∈ Finset.univ \ gadgetEdges C.hardHDFPA
      (copyGadget (C.outputBidder u) (C.inputBidder u) (C.copyHelper u) (C.copyAnchor u)) ids,
      if C.inputBidder u ∈ (C.hardHDFPA.edge e).participants then
        ((C.hardHDFPA.edge e).weight : ℝ) else 0) ≤ 40 / 2 := by
    have hs := Finset.sum_sdiff (f := fun e => fW C (C.inputBidder u) (C.hardHDFPA.edge e))
      (Finset.subset_univ (gadgetEdges C.hardHDFPA
        (copyGadget (C.outputBidder u) (C.inputBidder u) (C.copyHelper u) (C.copyAnchor u)) ids))
    have ht := total_eq C (fW C (C.inputBidder u))
    have hg := hsum (fW C (C.inputBidder u))
    have hb := hout_bound C hB u
    change ∑ e ∈ _, fW C (C.inputBidder u) (C.hardHDFPA.edge e) ≤ 40 / 2
    linarith
  have hH := (hard_family_GA C hn).1
  obtain ⟨h1, h2⟩ := copy_gadget_correct C.hardHDFPA hH rfl _ _ _ _ (copy_roles C u) 40
    (by norm_num) ids hocc hout p hp η hη
  refine ⟨h1, ?_⟩
  rw [← hsum, ← delta_eq]
  exact h2

/-- Facts about the output bidder of gate `g`. -/
theorem gate_out (hC : C.WellFormed) (hB : C.BoundedInput) (hn : 0 < C.n)
    (g : Fin C.gates.length) (G : Gadget C.HardBidder) (ids : Fin G.auctions.length → Fin C.hardHDFPA.edges.length)
    (hsum : ∀ f : AuctionEdge C.HardBidder → ℝ, ∑ e ∈ gadgetEdges C.hardHDFPA G ids,
        f (C.hardHDFPA.edge e) = GB C f g)
    (hGB : GB C (fW C (C.outputBidder (C.gates[g]).output)) g ≤ 400) :
    (∀ q : C.HardBidder → ℝ, C.hardHDFPA.LegalBinary q →
      C.hardHDFPA.totalDelta q (C.outputBidder (C.gates[g]).output) =
        C.hardHDFPA.delta q (gadgetEdges C.hardHDFPA G ids) (C.outputBidder (C.gates[g]).output)) ∧
    C.hardHDFPA.incidentWeight (C.outputBidder (C.gates[g]).output) ≤ 2000 := by
  set w := (C.gates[g]).output with hw
  constructor
  · intro q hq
    rw [delta_eq, hsum, HDFPA.totalDelta, delta_eq, total_eq]
    have h1 : ∑ u, CB C (fD C q (C.outputBidder w)) u = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      by_cases hu : u = w
      · subst hu
        exact (copy_apply C hC hB hn _ q hq 0 le_rfl).2
      · exact blk_zero C _ _ (fun E hE => fD_zero C q _ E (y_not_cb C w u hu E hE))
    have h2 : ∑ g', GB C (fD C q (C.outputBidder w)) g' = GB C (fD C q (C.outputBidder w)) g := by
      apply Finset.sum_eq_single g
      · intro g' _ hne
        exact blk_zero C _ _ (fun E hE => fD_zero C q _ E (y_not_gate C hC g g' hne E hE))
      · simp
    rw [h1, h2, zero_add]
  · rw [incident_eq, total_eq]
    have h1 : ∑ u, CB C (fW C (C.outputBidder w)) u = CB C (fW C (C.outputBidder w)) w := by
      apply Finset.sum_eq_single w
      · intro u _ hu
        exact blk_zero C _ _ (fun E hE => fW_zero C _ E (y_not_cb C w u hu E hE))
      · simp
    have h2 : ∑ g', GB C (fW C (C.outputBidder w)) g' = GB C (fW C (C.outputBidder w)) g := by
      apply Finset.sum_eq_single g
      · intro g' _ hne
        exact blk_zero C _ _ (fun E hE => fW_zero C _ E (y_not_gate C hC g g' hne E hE))
      · simp
    have h3 : CB C (fW C (C.outputBidder w)) w = 1600 := by
      simp [CB, cb, copyGadget, fW, outputBidder, inputBidder, copyHelper, copyAnchor]
      norm_num
    rw [h1, h2, h3]
    linarith

end GA
end CorrelatedAuctionComplexity.Main

namespace CorrelatedAuctionComplexity.Main
namespace GA
open GeneralizedCircuit

variable (C : GeneralizedCircuit)

theorem sum_apply (hC : C.WellFormed) (hB : C.BoundedInput) (hn : 0 < C.n)
    (g : Fin C.gates.length) (u v w : Fin C.n) (hG : C.gates[g] = .sum u v w)
    (q : C.HardBidder → ℝ) (hq : C.hardHDFPA.LegalBinary q) (η : ℝ) (hη : 0 ≤ η)
    (hne : C.hardHDFPA.IsNE η (C.hardHDFPA.binaryProfile q)) :
    |q (C.outputBidder w) - min (q (C.inputBidder u) + q (C.inputBidder v)) 1| ≤ 4000 * η := by
  obtain ⟨h0, hz, he⟩ := gateAuctions_sum C g u v w hG
  obtain ⟨ids, hocc, hsum⟩ := gate_occ C g _ he (by
    intro a ha
    simp only [sumGadget, List.mem_cons, List.mem_ofFn] at ha
    rcases ha with rfl | ⟨i, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩)
  have hw : (C.gates[g]).output = w := by rw [hG]; rfl
  obtain ⟨hout, hinc⟩ := gate_out C hC hB hn g _ ids hsum (by
    rw [hw, GB, he]
    simp [sumGadget, fW, outputBidder, inputBidder]
    norm_num)
  rw [hw] at hout hinc
  have hroles : SumRoles C.hardHDFPA (C.inputBidder u) (C.inputBidder v) (C.outputBidder w)
      (.inr (.inr ⟨g, ⟨0, h0⟩⟩)) (fun j => .inr (.inr ⟨g, ⟨j.val + 1, hz j⟩⟩)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [List.ofFn_succ, outputBidder]
    · simp [List.ofFn_succ, outputBidder, inputBidder]
    · simp [hardHDFPA, inputBidder]
    · simp [hardHDFPA, inputBidder]
    · simp [hardHDFPA, outputBidder]
    · simp [hardHDFPA]
    · intro j; simp [hardHDFPA]
  have := (sum_gadget_correct C.hardHDFPA (hard_family_GA C hn).1 rfl _ _ _ _ _ hroles ids hocc
    hout 2000 hinc q hq η hη).2.2 hne
  have hm : max (300 : ℝ) (2 * 2000) = 4000 := by norm_num
  rwa [hm] at this

theorem neg_apply (hC : C.WellFormed) (hB : C.BoundedInput) (hn : 0 < C.n)
    (g : Fin C.gates.length) (u w : Fin C.n) (hG : C.gates[g] = .neg u w)
    (q : C.HardBidder → ℝ) (hq : C.hardHDFPA.LegalBinary q) (η : ℝ) (hη : 0 ≤ η)
    (hne : C.hardHDFPA.IsNE η (C.hardHDFPA.binaryProfile q)) :
    |q (C.outputBidder w) - (1 - q (C.inputBidder u))| ≤ 4000 * η := by
  obtain ⟨h0, hz, he⟩ := gateAuctions_neg C g u w hG
  obtain ⟨ids, hocc, hsum⟩ := gate_occ C g _ he (by
    intro a ha
    simp only [notGadget, List.mem_cons, List.mem_ofFn] at ha
    rcases ha with rfl | ⟨i, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩)
  have hw : (C.gates[g]).output = w := by rw [hG]; rfl
  obtain ⟨hout, hinc⟩ := gate_out C hC hB hn g _ ids hsum (by
    rw [hw, GB, he]
    simp [notGadget, fW, outputBidder, inputBidder]
    norm_num)
  rw [hw] at hout hinc
  have hroles : NotRoles C.hardHDFPA (C.inputBidder u) (C.outputBidder w)
      (.inr (.inr ⟨g, ⟨0, h0⟩⟩)) (fun j => .inr (.inr ⟨g, ⟨j.val + 1, hz j⟩⟩)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [List.ofFn_succ, outputBidder, inputBidder]
    · simp [hardHDFPA, inputBidder]
    · simp [hardHDFPA, outputBidder]
    · simp [hardHDFPA]
    · intro j; simp [hardHDFPA]
  have := (not_gadget_correct C.hardHDFPA (hard_family_GA C hn).1 rfl _ _ _ _ hroles ids hocc
    hout 2000 hinc q hq η hη).2.2 hne
  have hm : max (300 : ℝ) (2 * 2000) = 4000 := by norm_num
  rwa [hm] at this

theorem hard_hdfpa_solution_GA (hC : C.WellFormed) (hB : C.BoundedInput) (hn : 0 < C.n)
    (η : ℝ) (hη : 0 ≤ η) (q : C.HardBidder → ℝ) (hq : C.hardHDFPA.LegalBinary q)
    (hne : C.hardHDFPA.IsNE η (C.hardHDFPA.binaryProfile q)) :
    C.Solution (6000 * η) (fun u => q (C.outputBidder u)) := by
  have hcopy : ∀ u, |q (C.inputBidder u) - q (C.outputBidder u)| ≤ 300 * η :=
    fun u => (copy_apply C hC hB hn u q hq η hη).1 hne
  refine ⟨fun u => ⟨(hq.1 _).1, by have := (hq.1 (C.outputBidder u)).2; nlinarith⟩, ?_⟩
  intro G hGm
  obtain ⟨i, hi, hGi⟩ := List.mem_iff_getElem.1 hGm
  rcases G with ⟨u, v, w⟩ | ⟨u, w⟩
  · have h1 := sum_apply C hC hB hn ⟨i, hi⟩ u v w hGi q hq η hη hne
    have hu := hcopy u
    have hv := hcopy v
    show |q (C.outputBidder w) - min (q (C.outputBidder u) + q (C.outputBidder v)) 1| ≤ 6000 * η
    have hmin := abs_min_sub_min_le_max (q (C.inputBidder u) + q (C.inputBidder v)) 1
      (q (C.outputBidder u) + q (C.outputBidder v)) 1
    rw [sub_self, abs_zero] at hmin
    have hab : |q (C.inputBidder u) + q (C.inputBidder v) -
        (q (C.outputBidder u) + q (C.outputBidder v))| ≤ 600 * η := by
      have := abs_add_le (q (C.inputBidder u) - q (C.outputBidder u))
        (q (C.inputBidder v) - q (C.outputBidder v))
      rw [show q (C.inputBidder u) - q (C.outputBidder u) + (q (C.inputBidder v) - q (C.outputBidder v))
        = q (C.inputBidder u) + q (C.inputBidder v) -
          (q (C.outputBidder u) + q (C.outputBidder v)) by ring] at this
      linarith
    have hmax : max |q (C.inputBidder u) + q (C.inputBidder v) -
        (q (C.outputBidder u) + q (C.outputBidder v))| 0 ≤ 600 * η :=
      max_le hab (by positivity)
    have := abs_sub_le (q (C.outputBidder w))
      (min (q (C.inputBidder u) + q (C.inputBidder v)) 1)
      (min (q (C.outputBidder u) + q (C.outputBidder v)) 1)
    linarith
  · have h1 := neg_apply C hC hB hn ⟨i, hi⟩ u w hGi q hq η hη hne
    have hu := hcopy u
    show |q (C.outputBidder w) - (1 - q (C.outputBidder u))| ≤ 6000 * η
    rw [abs_le] at h1 hu ⊢
    constructor <;> linarith [h1.1, h1.2, hu.1, hu.2]

end GA
end CorrelatedAuctionComplexity.Main

open CorrelatedAuctionComplexity.Main

theorem solution (C : GeneralizedCircuit) (hC : C.WellFormed) (hB : C.BoundedInput)
    (hn : 0 < C.n) (η : ℝ) (hη : 0 ≤ η) (q : C.HardBidder → ℝ)
    (hq : C.hardHDFPA.LegalBinary q)
    (hne : C.hardHDFPA.IsNE η (C.hardHDFPA.binaryProfile q)) :
    C.Solution (6000 * η) (fun u => q (C.outputBidder u)) :=
  GA.hard_hdfpa_solution_GA C hC hB hn η hη q hq hne
