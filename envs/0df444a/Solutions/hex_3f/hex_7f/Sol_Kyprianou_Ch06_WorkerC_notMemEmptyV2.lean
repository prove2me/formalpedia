-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.notMemEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:05:09.918524+00:00
-- url     : https://prove2.me/submissions/7168be51-955e-4abc-b6e1-3d411e208b33

import Mathlib
set_option autoImplicit false
theorem solution
    {alpha : Type} (a : alpha) : a ∉ (∅ : Set alpha) := by
  simp
