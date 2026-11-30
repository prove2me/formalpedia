-- Prove2me | solution 1 for IncentiveFinNet.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T00:46:54.129524+00:00
-- url     : https://prove2.me/submissions/2c1c5d40-452f-4dc6-aaa1-d33dc8fcf711

import Definitions.hex_8b.hex_e0.Def_IncentiveFinNet_NetworkSetting
import Definitions.hex_32.hex_39.Def_IncentiveFinNet_Stable
import Definitions.hex_a1.hex_6b.Def_IncentiveFinNet_Supplement_HigherOrderNashStable
import Definitions.hex_d3.hex_09.Def_IncentiveFinNet_Supplement_ResultingNetwork
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open IncentiveFinNet IncentiveFinNet.Supplement
end

open Matrix
namespace IncentiveFinNet.Supplement

/-- **Theorem 3 (Higher-Order Nash Stability)**, Jalan, Chakrabarti, Sarkar, arXiv:2212.06808v3,
p.13 (restated in A.6, p.37): "Any stable point `(W, P)` is Higher-Order Nash Stable."

Stated for every network setting and every stable point (Definition 3). Higher-Order Nash
Stability is `HigherOrderNashStable` (Definition 5, p.13) with the resulting networks of
`ResultingNetwork` (Definition 4, pp.12–13).

**Formalization Note** The cartel clause ranges over nonempty proper subsets; the printed clause
fails at the empty cartel for every `(W, P)` (see `HigherOrderNashStable`). The Nash clause covers
every keep-or-cancel choice for rejected proposals, which includes the paper's rule. -/
theorem _root_.solution {n : ℕ} (S : NetworkSetting n) (W P : Matrix (Fin n) (Fin n) ℝ)
    (h : Stable S W P) : HigherOrderNashStable S W P  := by
  classical
  obtain ⟨⟨hW, hP, hz⟩, hmax⟩ := h
  have Ws : ∀ a b, W a b = W b a := fun a b => by
    have := congrFun (congrFun hW b) a; simpa [Matrix.transpose_apply] using this
  have Pa : ∀ a b, P a b = -P b a := fun a b => by
    have := congrFun (congrFun hP b) a; simpa [Matrix.transpose_apply] using this
  have ut : ∀ (i : Fin n) (X Y Z : Matrix (Fin n) (Fin n) ℝ),
      S.utility i X Y = S.utility i X Z - ∑ l, X l i * (Y l i - Z l i) := by
    intro i X Y Z
    unfold IncentiveFinNet.NetworkSetting.utility
    have e : ∑ l, X l i * (S.M l i - Y l i) = ∑ l, X l i * (S.M l i - Z l i) - ∑ l, X l i * (Y l i - Z l i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [e]; ring
  refine ⟨⟨hW, hP, hz⟩, ?_, ?_⟩
  · intro i w' p' W' P' hR
    obtain ⟨hother, hout, hin, hself⟩ := hR
    have key : ∀ j, j ∈ S.J i → j ≠ i →
        (W' j i = W' i j) ∧ 0 ≤ W' j i * (P' j i - P j i) := by
      intro j hj hji
      obtain ⟨acc, rej⟩ := hin j hj hji
      by_cases hc : S.utility j W P < S.utility j (replaceEdge W P i j (w' j) (p' j)).1 (replaceEdge W P i j (w' j) (p' j)).2
      · obtain ⟨a1, a2, a3, a4⟩ := acc hc
        refine ⟨by rw [a1, a2], ?_⟩
        set Wr := (replaceEdge W P i j (w' j) (p' j)).1 with hWr
        set Pr := (replaceEdge W P i j (w' j) (p' j)).2 with hPr
        have Wrv : ∀ a b, Wr a b = if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then w' j else W a b := fun a b => rfl
        have Prv : ∀ a b, Pr a b = if a = i ∧ b = j then p' j else if a = j ∧ b = i then -p' j else P a b := fun a b => rfl
        have feas : IncentiveFinNet.Feasible S Wr P := by
          refine ⟨?_, hP, fun a b hab => ⟨?_, (hz a b hab).2⟩⟩
          · ext a b
            rw [Matrix.transpose_apply, Wrv, Wrv]
            refine if_congr ?_ rfl (Ws b a)
            constructor
            · rintro (⟨x, y⟩ | ⟨x, y⟩)
              · exact Or.inr ⟨y, x⟩
              · exact Or.inl ⟨y, x⟩
            · rintro (⟨x, y⟩ | ⟨x, y⟩)
              · exact Or.inr ⟨y, x⟩
              · exact Or.inl ⟨y, x⟩
          · rw [Wrv, if_neg, (hz a b hab).1]
            rintro (⟨x, y⟩ | ⟨x, y⟩)
            · rw [x, y] at hab; exact hab hj
            · rw [x, y] at hab; exact hab ((S.J_symm i j).1 hj)
        have h1 := hmax j Wr feas
        have h2 := ut j Wr Pr P
        have h3 : ∑ l, Wr l j * (Pr l j - P l j) = w' j * (p' j - P i j) := by
          rw [Finset.sum_eq_single i]
          · rw [Wrv, Prv, if_pos (Or.inl ⟨rfl, rfl⟩), if_pos ⟨rfl, rfl⟩]
          · intro l _ hl
            have : Pr l j = P l j := by
              rw [Prv, if_neg (fun h => hl h.1), if_neg (fun h => hji h.2)]
            rw [this, sub_self, mul_zero]
          · simp
        have h4 : w' j * (p' j - P i j) < 0 := by
          rw [h3] at h2
          linarith
        rw [a2, a4, Pa j i]
        linarith
      · rcases rej hc with ⟨b1, b2, _, b4⟩ | ⟨b1, b2, _, _⟩
        · exact ⟨by rw [b1, b2, Ws], by rw [b4, sub_self, mul_zero]⟩
        · exact ⟨by rw [b1, b2], by rw [b2, zero_mul]⟩
    have outW : ∀ j, j ∉ S.J i → W' i j = 0 ∧ W' j i = 0 := by
      intro j hj
      obtain ⟨c1, c2, _, _⟩ := hout j hj
      have z := (hz i j hj).1
      exact ⟨by rw [c1, z], by rw [c2, Ws, z]⟩
    have symi : ∀ a, W' a i = W' i a := by
      intro a
      by_cases hai : a = i
      · rw [hai]
      by_cases haJ : a ∈ S.J i
      · exact (key a haJ hai).1
      · rw [(outW a haJ).1, (outW a haJ).2]
    have feas : IncentiveFinNet.Feasible S W' P := by
      refine ⟨?_, hP, fun a b hab => ⟨?_, (hz a b hab).2⟩⟩
      · ext a b
        rw [Matrix.transpose_apply]
        by_cases ha : a = i
        · rw [ha]; exact symi b
        by_cases hb : b = i
        · rw [hb]; exact (symi a).symm
        rw [(hother a b ha hb).1, (hother b a hb ha).1, Ws]
      · by_cases ha : a = i
        · subst ha; exact (outW b hab).1
        by_cases hb : b = i
        · subst hb; exact (outW a (fun h => hab ((S.J_symm a b).2 h))).2
        rw [(hother a b ha hb).1]; exact (hz a b hab).1
    have nonneg : 0 ≤ ∑ l, W' l i * (P' l i - P l i) := by
      refine Finset.sum_nonneg (fun l _ => ?_)
      by_cases hl : l ∈ S.J i
      · by_cases hli : l = i
        · subst hli
          rw [(hself hl).2, sub_self, mul_zero]
        · exact (key l hl hli).2
      · rw [(outW l hl).2, zero_mul]
    have h1 := hmax i W' feas
    have h2 := ut i W' P' P
    intro hlt
    linarith
  · intro T hT _ W' P' hf hagree hall
    obtain ⟨hW', hP', hz'⟩ := hf
    have W's : ∀ a b, W' a b = W' b a := fun a b => by
      have := congrFun (congrFun hW' b) a; simpa [Matrix.transpose_apply] using this
    have P'a : ∀ a b, P' a b = -P' b a := fun a b => by
      have := congrFun (congrFun hP' b) a; simpa [Matrix.transpose_apply] using this
    have feas : IncentiveFinNet.Feasible S W' P := ⟨hW', hP, fun a b hab => ⟨(hz' a b hab).1, (hz a b hab).2⟩⟩
    have pointwise : ∀ k l, W' l k * (P' l k - P l k) = if l ∈ T then W' l k * (P' l k - P l k) else 0 := by
      intro k l
      split_ifs with h
      · rfl
      · rw [(hagree l k (Or.inl h)).2, sub_self, mul_zero]
    have zero : ∑ k ∈ T, ∑ l, W' l k * (P' l k - P l k) = 0 := by
      have e : ∑ k ∈ T, ∑ l, W' l k * (P' l k - P l k) = ∑ k ∈ T, ∑ l ∈ T, W' l k * (P' l k - P l k) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        conv_lhs => arg 2; ext l; rw [pointwise k l]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [e]
      have : ∑ k ∈ T, ∑ l ∈ T, W' l k * (P' l k - P l k) = -∑ k ∈ T, ∑ l ∈ T, W' l k * (P' l k - P l k) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [W's a b, P'a a b, Pa a b]; ring
      linarith
    have total : ∑ k ∈ T, S.utility k W' P' = ∑ k ∈ T, S.utility k W' P := by
      have : ∀ k ∈ T, S.utility k W' P' = S.utility k W' P - ∑ l, W' l k * (P' l k - P l k) := fun k _ => ut k W' P' P
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, zero, sub_zero]
    have a : ∑ k ∈ T, S.utility k W' P ≤ ∑ k ∈ T, S.utility k W P := Finset.sum_le_sum (fun k _ => hmax k W' feas)
    have c : ∑ k ∈ T, S.utility k W P < ∑ k ∈ T, S.utility k W' P' := Finset.sum_lt_sum_of_nonempty hT hall
    linarith


end IncentiveFinNet.Supplement

