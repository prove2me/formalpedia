-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.query_block_packing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:07:32.183153+00:00
-- url     : https://prove2.me/submissions/9b553e61-b6fd-4ec5-8bbc-9efcfba6af14

import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

theorem block_count_aux (n : ℝ) (l : List (List ℝ)) (h : ∀ B ∈ l, n ≤ B.sum) :
    (l.length : ℝ) * n ≤ (l.map List.sum).sum := by
  induction l with
  | nil => simp
  | cons B rest ih =>
    have hB := h B (by simp)
    have hr := ih (fun B' hB' => h B' (by simp [hB']))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    push_cast
    linarith

theorem solution (n c : ℝ) (hn : 0 < n) (hc : 0 ≤ c) (blocks : List (List ℝ))
    (hnn : ∀ B ∈ blocks, ∀ x ∈ B, 0 ≤ x)
    (hsmall : ∀ B ∈ blocks, ∀ x ∈ B, x ≤ c * n)
    -- a block is closed when its cumulative size first reaches n (the last block may be partial)
    (hfull : ∀ B ∈ blocks.dropLast, n ≤ B.sum)
    (hfirst : ∀ B ∈ blocks, B.dropLast.sum < n) :
    -- the number of blocks is at most 1 + S / n, with S the total normalized size
    (blocks.length : ℝ) ≤ 1 + (blocks.map List.sum).sum / n ∧
    -- and every block has normalized size below n + c n
    ∀ B ∈ blocks, B.sum < n + c * n := by
  constructor
  · rcases List.eq_nil_or_concat blocks with h | ⟨l, last, rfl⟩
    · subst h; simp
    · simp only [List.concat_eq_append, List.dropLast_concat] at hfull hnn ⊢
      have h1 := block_count_aux n l hfull
      have hlast : 0 ≤ last.sum := List.sum_nonneg (fun x hx => hnn last (by simp) x hx)
      simp only [List.length_append, List.length_cons, List.length_nil, List.map_append,
        List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      push_cast
      have : ((l.map List.sum).sum + last.sum) / n ≥ (l.length : ℝ) := by
        rw [ge_iff_le, le_div_iff₀ hn]; linarith
      linarith
  · intro B hB
    rcases List.eq_nil_or_concat B with h | ⟨L, b, rfl⟩
    · subst h; simp; nlinarith
    · have hb := hsmall _ hB b (by simp)
      have hL := hfirst _ hB
      simp only [List.concat_eq_append, List.dropLast_concat] at hL ⊢
      simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      linarith
