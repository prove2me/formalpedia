-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailCoeMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:53:29.079313+00:00
-- url     : https://prove2.me/submissions/fac13391-638f-408c-83cd-6287ae1188bc

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (s t : NNReal) (h : s ≤ t) :
    (s : WithTop NNReal) ≤ (t : WithTop NNReal) := by
  exact_mod_cast h
