-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.subsetInterLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:44:28.200819+00:00
-- url     : https://prove2.me/submissions/1e224496-21f5-48ce-ba4a-c604cd58ada0

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T : Set α) : S ∩ T ⊆ S := by
  exact Set.inter_subset_left
