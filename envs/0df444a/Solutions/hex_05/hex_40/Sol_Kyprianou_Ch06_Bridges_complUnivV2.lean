-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.complUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:56:02.28853+00:00
-- url     : https://prove2.me/submissions/e0e64667-388b-4af1-97f9-40e6f5013019

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) : Set.compl (Set.univ : Set α) = (∅ : Set α) := by
  exact Set.compl_univ
