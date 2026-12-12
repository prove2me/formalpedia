-- Prove2me | solution 1 for CovariantQECGeometry.dicke_reference_code_marginal_invariance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:56:16.110058+00:00
-- url     : https://prove2.me/submissions/97bed450-ab5c-4794-b88f-708566863727

import Mathlib
import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5
open CovariantQECGeometry

theorem solution (M m : Int) :
    (M - m) * (M + m) + m * m = M * M
    ∧ (M + m) + 0 = m + M
    ∧ (M + m) - M = m := by
  refine ⟨by ring, by ring, by ring⟩
