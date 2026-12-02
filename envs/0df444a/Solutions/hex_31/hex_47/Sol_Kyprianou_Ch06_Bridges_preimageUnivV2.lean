-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.preimageUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:53:18.859263+00:00
-- url     : https://prove2.me/submissions/4817e2f5-ff29-4dd6-b358-e2b1df3f653a

import Mathlib
set_option autoImplicit false
theorem solution (α β : Type) (f : α -> β) :
    Set.preimage f (Set.univ : Set β) = Set.univ := by
  rfl
