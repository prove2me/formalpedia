-- Prove2me | solution 2 for WorkbookSource.plus_17740
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:29:18.114837+00:00
-- url     : https://prove2.me/submissions/6d7ae83a-1552-4113-8988-7cd481654bff

import Mathlib
open Real Nat
theorem solution (P : ℕ → Prop) : (∀ N, ∃ n > N, P n) ↔ ¬ (∃ N, ∀ n > N, ¬ P n) := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
