-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.subsetInterLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:39.507285+00:00
-- url     : https://prove2.me/submissions/4d51d017-45de-415d-8813-95393ca194f3

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T : Set α) : S ∩ T ⊆ S := by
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
