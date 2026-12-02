-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.preimageMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:53:57.371433+00:00
-- url     : https://prove2.me/submissions/26796d23-3998-4042-a5e7-7022a033f2ec

import Mathlib
set_option autoImplicit false
theorem solution (α β : Type) (f : α → β) (s t : Set β) (h : s ⊆ t) :
    f ⁻¹' s ⊆ f ⁻¹' t := by
  intro x hx
  exact h hx
