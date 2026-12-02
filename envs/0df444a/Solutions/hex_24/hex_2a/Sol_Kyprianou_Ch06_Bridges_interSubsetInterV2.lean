-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.interSubsetInterV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:00:35.399908+00:00
-- url     : https://prove2.me/submissions/5bb8518d-6919-4dcc-bf9c-d24a7f548fbe

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T U V : Set α) (h1 : S ⊆ T) (h2 : U ⊆ V) : S ∩ U ⊆ T ∩ V := by
  exact Set.inter_subset_inter h1 h2
