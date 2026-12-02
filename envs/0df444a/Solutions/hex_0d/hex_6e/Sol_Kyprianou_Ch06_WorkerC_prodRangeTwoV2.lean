-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.prodRangeTwoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:18:28.497002+00:00
-- url     : https://prove2.me/submissions/0d362a35-2e08-4066-8b3e-cee781281221

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Nat → Real) : ∏ i ∈ Finset.range 2, f i = f 0 * f 1 := by
  have h2 : (2 : Nat) = 1 + 1 := by
    norm_num
  conv_lhs => rw [h2]
  rw [Finset.prod_range_succ]
  have h1 : ∏ i ∈ Finset.range 1, f i = f 0 := by
    simp
  rw [h1]
