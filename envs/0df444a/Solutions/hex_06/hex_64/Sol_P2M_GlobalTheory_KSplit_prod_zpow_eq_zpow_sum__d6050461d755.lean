-- Prove2me | solution 1 for P2M_GlobalTheory_KSplit_prod_zpow_eq_zpow_sum__d6050461d755
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T17:22:29.762735+00:00
-- url     : https://prove2.me/submissions/75e8656c-871b-4131-843c-24fe8d6fc1b3

import Mathlib
set_option autoImplicit false
theorem solution {G ι : Type*} [CommGroup G] (a : G) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]
