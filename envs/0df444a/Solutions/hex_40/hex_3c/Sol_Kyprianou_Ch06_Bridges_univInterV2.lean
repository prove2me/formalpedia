-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.univInterV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:36:16.75355+00:00
-- url     : https://prove2.me/submissions/3161f019-d9aa-46e2-9ff7-f7066e2927c0

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : Set.univ ∩ S = S := by
  simp
