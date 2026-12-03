-- Prove2me | solution 1 for CycleLengthsExp.WellSpread.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T20:36:00.800335+00:00
-- url     : https://prove2.me/submissions/86fc62ec-54a0-4026-9584-9dce2f5b6ebf

import Mathlib
import Definitions.hex_b1.hex_1a.Def_CycleLengthsExp_WellSpread_Setting

/-!
Depth-first search from `v`, kept as a stack `q : Walk x v` (top `x`) and a finished set `S`
with `N(S) ⊆ S ∪ q`. If `x` has a neighbour off `S ∪ q`, push it. Otherwise put `x` into `S`:
if `S ∪ {x}` has `k` vertices, its external neighbours lie on `q` minus `x`, so
`ℓ ≤ q.length`; if fewer and the stack is `[v]`, the set `S ∪ {v}` is closed and contains the
component of `v`, which has at least `k` vertices; otherwise pop `x`. The measure
`2 (k - |S|) + (n + 1 - |q|)` drops at each step. Finally truncate the path to length `ℓ`.
-/

open CycleLengthsExp.WellSpread

theorem dfs_aux (n : ℕ) (G : SimpleGraph (Fin n)) (k ℓ : ℕ)
    (hW : ∀ W : Set (Fin n), W.ncard = k → ℓ ≤ (extNbhd G W).ncard)
    (v : Fin n) (hv : k ≤ (G.connectedComponentMk v).supp.ncard) :
    ∀ m : ℕ, ∀ (x : Fin n) (q : G.Walk x v) (S : Finset (Fin n)), q.IsPath →
      (∀ s ∈ S, s ∉ q.support) →
      (∀ s ∈ S, ∀ y, G.Adj s y → y ∈ S ∨ y ∈ q.support) → S.card < k →
      2 * (k - S.card) + (n + 1 - q.support.length) ≤ m →
      ∃ (w : Fin n) (p : G.Walk w v), p.IsPath ∧ ℓ ≤ p.length := by
  intro m
  induction m with
  | zero => intro x q S _ _ _ hS hm; omega
  | succ m ih =>
    intro x q S hq hdisj hinv hS hm
    have hlen : q.support.length ≤ n := by
      simpa using hq.support_nodup.length_le_card
    by_cases hext : ∃ y, G.Adj x y ∧ y ∉ S ∧ y ∉ q.support
    · obtain ⟨y, hxy, hyS, hyq⟩ := hext
      have hlen' := (hq.cons (h := hxy.symm) hyq).length_lt
      simp only [Fintype.card_fin, SimpleGraph.Walk.length_cons] at hlen'
      refine ih y (.cons hxy.symm q) S (hq.cons hyq) ?_ ?_ hS ?_
      · intro s hs h
        rcases (SimpleGraph.Walk.mem_support_iff _).1 h with h | h
        · exact hyS (h ▸ hs)
        · exact hdisj s hs h
      · intro s hs z hz
        rcases hinv s hs z hz with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])
      · simp only [SimpleGraph.Walk.support_cons, List.length_cons,
          SimpleGraph.Walk.length_support] at hm ⊢
        omega
    · push Not at hext
      have hxS : x ∉ S := fun h => hdisj x h q.start_mem_support
      -- every neighbour of a vertex of `S ∪ {x}` lies in `S ∪ q`
      have hcl : ∀ s ∈ insert x S, ∀ y, G.Adj s y → y ∈ S ∨ y ∈ q.support := by
        intro s hs y hy
        rcases Finset.mem_insert.1 hs with rfl | hs
        · by_cases h : y ∈ S
          · exact Or.inl h
          · exact Or.inr (hext y hy h)
        · exact hinv s hs y hy
      by_cases hk : (insert x S).card = k
      · refine ⟨x, q, hq, ?_⟩
        have h1 := hW (↑(insert x S)) (by rw [Set.ncard_coe_finset, hk])
        have hsub : extNbhd G (↑(insert x S) : Set (Fin n)) ⊆ ↑q.support.tail.toFinset := by
          rintro y ⟨hyW, u, hu, huy⟩
          have hyW' : y ∉ insert x S := hyW
          rcases hcl u hu y huy with h | h
          · exact absurd (Finset.mem_insert_of_mem h) hyW'
          · have hyx : y ≠ x := fun e => hyW' (e ▸ Finset.mem_insert_self _ _)
            rw [← SimpleGraph.Walk.cons_tail_support] at h
            rcases List.mem_cons.1 h with e | h
            · exact absurd e hyx
            · exact Finset.mem_coe.2 (List.mem_toFinset.2 h)
        have h2 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        rw [Set.ncard_coe_finset] at h2
        have h3 := List.toFinset_card_le q.support.tail
        rw [List.length_tail, SimpleGraph.Walk.length_support] at h3
        omega
      · have hcard : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hxS
        rcases q with _ | ⟨hxx', q'⟩
        ·
          -- `S ∪ {v}` is closed, so it contains the component of `v`
          have hclosed : ∀ a w (p : G.Walk a w), a ∈ insert v S → w ∈ insert v S := by
            intro a w p
            induction p with
            | nil => exact id
            | @cons a b c hab p ihp =>
              intro ha
              apply ihp
              rcases hcl a ha b hab with h | h
              · exact Finset.mem_insert_of_mem h
              · simp at h; simp [h]
          have hsub : (G.connectedComponentMk v).supp ⊆ ↑(insert v S) := by
            intro w hw
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
              SimpleGraph.ConnectedComponent.eq] at hw
            exact hclosed v w hw.some.reverse (Finset.mem_insert_self _ _)
          have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
          rw [Set.ncard_coe_finset] at this
          omega
        ·
          rw [SimpleGraph.Walk.cons_isPath_iff] at hq
          have hlen2 : q'.support.length + 1 ≤ n := by simpa using hlen
          refine ih _ q' (insert x S) hq.1 ?_ ?_ (by omega) ?_
          · intro s hs h
            rcases Finset.mem_insert.1 hs with rfl | hs
            · exact hq.2 h
            · exact hdisj s hs (by simp [h])
          · intro s hs y hy
            rcases hcl s hs y hy with h | h
            · exact Or.inl (Finset.mem_insert_of_mem h)
            · rcases (SimpleGraph.Walk.mem_support_iff _).1 h with h | h
              · exact Or.inl (h ▸ Finset.mem_insert_self _ _)
              · exact Or.inr h
          · simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hm
            omega

theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) (k ℓ : ℕ)
    (hk : 0 < k) (hℓ : 0 < ℓ) (hn : k < n)
    (hW : ∀ W : Set (Fin n), W.ncard = k → ℓ ≤ (extNbhd G W).ncard)
    (v : Fin n) (hv : k ≤ (G.connectedComponentMk v).supp.ncard) :
    ∃ (w : Fin n) (p : G.Walk v w), p.IsPath ∧ p.length = ℓ := by
  obtain ⟨w, p, hp, hlen⟩ := dfs_aux n G k ℓ hW v hv (2 * k + n + 1) v .nil ∅
    SimpleGraph.Walk.IsPath.nil (by simp) (by simp) (by simpa using hk) (by simp)
  refine ⟨_, p.reverse.take ℓ, hp.reverse.take ℓ, ?_⟩
  rw [SimpleGraph.Walk.take_length, SimpleGraph.Walk.length_reverse]
  omega
