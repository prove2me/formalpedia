-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.preimageMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:04.027007+00:00
-- url     : https://prove2.me/submissions/a8520c8b-aa45-452a-9370-b312a461fa90

import Mathlib
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α → β) (s t : Set β) (h : s ⊆ t) :
    f ⁻¹' s ⊆ f ⁻¹' t := by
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
