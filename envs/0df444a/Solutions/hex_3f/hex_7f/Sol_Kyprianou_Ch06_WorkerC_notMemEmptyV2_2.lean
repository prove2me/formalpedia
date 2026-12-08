-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.notMemEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:28:34.660562+00:00
-- url     : https://prove2.me/submissions/21a8d0ad-4911-47e4-ac21-32be0297acbc

import Mathlib
set_option autoImplicit false
theorem solution
    {alpha : Type} (a : alpha) : a ∉ (∅ : Set alpha) := by 
  first | rfl | trivial | tauto
