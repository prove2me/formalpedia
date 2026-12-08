-- Prove2me | solution 2 for WorkbookSource.problem_7649
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:16.889582+00:00
-- url     : https://prove2.me/submissions/71b05da1-ddfe-405c-845c-c498f89040b2

import Mathlib
open Real Nat
theorem solution : ∑ k ∈ Finset.filter (λ x => ¬ (4 ∣ x ∨ 7 ∣ x)) (Finset.range 100), 1 = 64 := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
