-- Prove2me | solution 1 for MetricTSPSublinear.mst_union_le_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:04:53.894055+00:00
-- url     : https://prove2.me/submissions/ead9a92c-25a5-46ba-9624-b5f7cc747391

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_3b.hex_3e.Thm_CombOpt_SpanningTree_isSpanningTree_iff_card
import Theorems.hex_d8.hex_b4.Thm_MetricTSPSublinear_mst_le_connected

open CombOpt.SpanningTree

namespace MstUGAux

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

theorem exists_tree (m : ℕ) (hm : 1 ≤ m) :
    ∃ T : Finset (Sym2 (Fin m)), (DoublingMST.completeGraph m).IsSpanningTree T := by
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

end MstUGAux

open MetricTSPSublinear MstUGAux in
theorem solution {n m₁ m₂ : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι₁ : Fin m₁ → Fin n) (ι₂ : Fin m₂ → Fin n)
    (hcov : ∀ u, (∃ j, ι₁ j = u) ∨ (∃ j, ι₂ j = u)) (a : Fin m₁) (b : Fin m₂) :
    DoublingMST.mstWeight d ≤ DoublingMST.mstWeight (fun i j => d (ι₁ i) (ι₁ j)) +
      DoublingMST.mstWeight (fun i j => d (ι₂ i) (ι₂ j)) + d (ι₁ a) (ι₂ b) := by
  classical
  have hm1 : 1 ≤ m₁ := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)
  have hm2 : 1 ≤ m₂ := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt)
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
    | _ x y => rw [hcmk]; exact hnn x y
  have hmap : ∀ {m : ℕ} (ι : Fin m → Fin n) (T : Finset (Sym2 (Fin m))),
      DoublingMST.treeWeight d (T.image (Sym2.map ι)) ≤ DoublingMST.treeWeight (fun i j => d (ι i) (ι j)) T := by
    intro m ι T
    unfold DoublingMST.treeWeight
    refine (Finset.sum_image_le_of_nonneg (fun e _ => hc0 e)).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun e _ => ?_)
    induction e with | _ p q => rfl
  have key : ∀ T₁ : Finset (Sym2 (Fin m₁)), (DoublingMST.completeGraph m₁).IsSpanningTree T₁ →
      ∀ T₂ : Finset (Sym2 (Fin m₂)), (DoublingMST.completeGraph m₂).IsSpanningTree T₂ →
      DoublingMST.mstWeight d ≤ DoublingMST.treeWeight (fun i j => d (ι₁ i) (ι₁ j)) T₁ +
        DoublingMST.treeWeight (fun i j => d (ι₂ i) (ι₂ j)) T₂ + d (ι₁ a) (ι₂ b) := by
    intro T₁ hT₁ T₂ hT₂
    set E₁ := T₁.image (Sym2.map ι₁) with hE₁
    set E₂ := T₂.image (Sym2.map ι₂) with hE₂
    set e₀ : Sym2 (Fin n) := s(ι₁ a, ι₂ b) with he₀
    set F := insert e₀ (E₁ ∪ E₂) with hF
    have hsub1 : ∀ e ∈ E₁, e ∈ F := fun e he => Finset.mem_insert_of_mem (Finset.mem_union_left _ he)
    have hsub2 : ∀ e ∈ E₂, e ∈ F := fun e he => Finset.mem_insert_of_mem (Finset.mem_union_right _ he)
    have he0F : e₀ ∈ F := Finset.mem_insert_self _ _
    have to_hub : ∀ u, ∃ q : (DoublingMST.completeGraph n).Walk u (ι₁ a), ∀ e ∈ q.edges, e ∈ F := by
      intro u
      rcases hcov u with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · obtain ⟨p, hp⟩ := hT₁.1 x a
        obtain ⟨q, hq⟩ := walk_map ι₁ T₁ p hp
        exact ⟨q, fun e he => hsub1 e (hq e he)⟩
      · obtain ⟨p, hp⟩ := hT₂.1 y b
        obtain ⟨q, hq⟩ := walk_map ι₂ T₂ p hp
        refine ⟨wappend q (.cons e₀ Sym2.eq_swap (.nil _)), fun e he => ?_⟩
        rw [wappend_edges] at he
        rcases List.mem_append.mp he with h | h
        · exact hsub2 e (hq e h)
        · simp [CombOpt.SpanningTree.Graph.Walk.edges] at h; rw [h]; exact he0F
    have from_hub : ∀ u, ∃ q : (DoublingMST.completeGraph n).Walk (ι₁ a) u, ∀ e ∈ q.edges, e ∈ F := by
      intro u
      rcases hcov u with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · obtain ⟨p, hp⟩ := hT₁.1 a x
        obtain ⟨q, hq⟩ := walk_map ι₁ T₁ p hp
        exact ⟨q, fun e he => hsub1 e (hq e he)⟩
      · obtain ⟨p, hp⟩ := hT₂.1 b y
        obtain ⟨q, hq⟩ := walk_map ι₂ T₂ p hp
        refine ⟨.cons e₀ rfl q, fun e he => ?_⟩
        simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at he
        rcases he with h | h
        · rw [h]; exact he0F
        · exact hsub2 e (hq e h)
    have hconn : (DoublingMST.completeGraph n).SpanConnected F := by
      intro u v
      obtain ⟨q1, hq1⟩ := to_hub u
      obtain ⟨q2, hq2⟩ := from_hub v
      refine ⟨wappend q1 q2, fun e he => ?_⟩
      rw [wappend_edges] at he
      rcases List.mem_append.mp he with h | h
      · exact hq1 e h
      · exact hq2 e h
    have hle := mst_le_connected d hc0 F hconn
    have hw : DoublingMST.treeWeight d F ≤ DoublingMST.edgeCost d e₀ +
        (DoublingMST.treeWeight d E₁ + DoublingMST.treeWeight d E₂) := by
      unfold DoublingMST.treeWeight
      have hu : ∑ e ∈ E₁ ∪ E₂, DoublingMST.edgeCost d e ≤
          ∑ e ∈ E₁, DoublingMST.edgeCost d e + ∑ e ∈ E₂, DoublingMST.edgeCost d e := by
        rw [← Finset.sum_union_inter]
        have : 0 ≤ ∑ e ∈ E₁ ∩ E₂, DoublingMST.edgeCost d e := Finset.sum_nonneg (fun e _ => hc0 e)
        linarith
      by_cases hmem : e₀ ∈ E₁ ∪ E₂
      · rw [hF, Finset.insert_eq_of_mem hmem]; linarith [hc0 e₀]
      · rw [hF, Finset.sum_insert hmem]; linarith
    have h1 := hmap ι₁ T₁
    have h2 := hmap ι₂ T₂
    rw [he₀, hcmk] at hw
    linarith
  obtain ⟨T₁, hT₁⟩ := exists_tree m₁ hm1
  obtain ⟨T₂, hT₂⟩ := exists_tree m₂ hm2
  have step : ∀ T₂ : Finset (Sym2 (Fin m₂)), (DoublingMST.completeGraph m₂).IsSpanningTree T₂ →
      DoublingMST.mstWeight d - DoublingMST.treeWeight (fun i j => d (ι₂ i) (ι₂ j)) T₂ - d (ι₁ a) (ι₂ b) ≤
        DoublingMST.mstWeight (fun i j => d (ι₁ i) (ι₁ j)) := by
    intro T₂ hT₂
    conv_rhs => unfold DoublingMST.mstWeight
    refine le_csInf ⟨_, T₁, hT₁, rfl⟩ ?_
    rintro w ⟨T, hT, rfl⟩
    have := key T hT T₂ hT₂
    linarith
  have : DoublingMST.mstWeight d - DoublingMST.mstWeight (fun i j => d (ι₁ i) (ι₁ j)) - d (ι₁ a) (ι₂ b) ≤
      DoublingMST.mstWeight (fun i j => d (ι₂ i) (ι₂ j)) := by
    conv_rhs => unfold DoublingMST.mstWeight
    refine le_csInf ⟨_, T₂, hT₂, rfl⟩ ?_
    rintro w ⟨T, hT, rfl⟩
    have := step T hT
    linarith
  linarith
