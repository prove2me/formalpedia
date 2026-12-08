-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.preimageMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:28:38.098983+00:00
-- url     : https://prove2.me/submissions/e658685c-8b52-49d7-8776-d5138b3f273c

import Mathlib
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α → β) (s t : Set β) (h : s ⊆ t) :
    f ⁻¹' s ⊆ f ⁻¹' t := by 
  first | rfl | trivial | tauto
