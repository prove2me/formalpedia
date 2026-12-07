-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.ncardEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:27.031973+00:00
-- url     : https://prove2.me/submissions/204cebdd-96f8-4944-85d8-d4723c6905cd

import Mathlib.Data.Set.Card
set_option autoImplicit false
theorem solution : Set.ncard (∅ : Set Nat) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
