-- Prove2me | solution 2 for WorkbookSource.plus_78904
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:29:07.722701+00:00
-- url     : https://prove2.me/submissions/50430154-9900-4351-a290-d1737db20188

import Mathlib
open Real Nat
theorem solution : 2 ^ 100 ≡ 1 [ZMOD 125] ∧ 2 ^ 100 ≡ 0 [ZMOD 8] → 2 ^ 100 ≡ 376 [ZMOD 1000] := by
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
