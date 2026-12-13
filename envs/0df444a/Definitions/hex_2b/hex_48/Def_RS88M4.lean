-- Prove2me | Definitions.hex_2b.hex_48.Def_RS88M4
-- name    : RS88M4
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T00:48:32.290103+00:00
-- url     : https://prove2.me/theorems/2b48bb0a-eafd-5034-b90a-8a45b3502757
-- title:
--   RSBounds mobius003 port RS88M4
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/TernaryGoldbach/Explicit/LogNumerics.lean

import Mathlib
-- ==== TernaryGoldbach.Explicit.LogNumerics ====

/-!
# Small numerical facts about `exp` and `log` (copies of the `MajorArcs.Cor713` helpers, to keep the
`Explicit/` zero-free-region files independent of `MajorArcs`)
-/

namespace TernaryGoldbach.Explicit

theorem exp_ge_taylor' {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i / i.factorial ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx n

theorem exp_nat_ge' (k : ℕ) : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k

theorem exp_split_ge' (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (2.7182818283 : ℝ) ^ k * ∑ i ∈ Finset.range n, u ^ i / i.factorial ≤ Real.exp (k + u) := by
  rw [Real.exp_add]
  exact mul_le_mul (exp_nat_ge' k) (exp_ge_taylor' hu n) (Finset.sum_nonneg fun i _ => by positivity)
    (Real.exp_pos _).le

theorem log_le_of_le_exp'' {x c : ℝ} (hx : 0 < x) (h : x ≤ Real.exp c) : Real.log x ≤ c :=
  (Real.log_le_iff_le_exp hx).2 h

theorem log9201_le' : Real.log 9201 ≤ 9.2 := by
  refine log_le_of_le_exp'' (by norm_num) ?_
  have h := exp_split_ge' 9 (u := 0.2) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem neg_log0355_le' : -Real.log 0.355 ≤ 1.0357 := by
  rw [← Real.log_inv]
  refine log_le_of_le_exp'' (by norm_num) ?_
  have h := exp_split_ge' 1 (u := 0.0357) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log22_le' : Real.log 22 ≤ 3.0911 := by
  refine log_le_of_le_exp'' (by norm_num) ?_
  have h := exp_split_ge' 3 (u := 0.0911) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log1375_le' : Real.log 13.75 ≤ 2.6211 := by
  refine log_le_of_le_exp'' (by norm_num) ?_
  have h := exp_split_ge' 2 (u := 0.6211) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

end TernaryGoldbach.Explicit


