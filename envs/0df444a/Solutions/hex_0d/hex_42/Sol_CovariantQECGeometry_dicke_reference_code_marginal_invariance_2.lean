-- Prove2me | solution 2 for CovariantQECGeometry.dicke_reference_code_marginal_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:59:41.567258+00:00
-- url     : https://prove2.me/submissions/be466c89-746d-4009-8489-0506e87d9a0c

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (M m : Int) :
    (M - m) * (M + m) + m * m = M * M
    ∧ (M + m) + 0 = m + M
    ∧ (M + m) - M = m := by
  grind
