-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.TailCoeNeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:40.566678+00:00
-- url     : https://prove2.me/submissions/7f6a1830-7888-4b08-bd15-02ab81db7275

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false
theorem solution
    (s : NNReal) : (s : WithTop NNReal) ≠ ⊤ := by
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
