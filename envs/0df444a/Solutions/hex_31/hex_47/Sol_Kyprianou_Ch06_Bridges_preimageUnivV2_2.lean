-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.preimageUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:48.866733+00:00
-- url     : https://prove2.me/submissions/93a2ee81-c051-46f2-a8f1-b565a6d53c5f

import Mathlib.Data.Set.Operations
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α -> β) :
    Set.preimage f (Set.univ : Set β) = Set.univ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
