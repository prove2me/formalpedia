-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC.notMemEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:50.977829+00:00
-- url     : https://prove2.me/submissions/4be3b007-ef38-4d76-bd76-423e8bf2ea96

import Mathlib
set_option autoImplicit false
theorem solution
    {alpha : Type} (a : alpha) : a ∉ (∅ : Set alpha) := by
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
