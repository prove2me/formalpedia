-- Prove2me | solution 1 for QuantumSchrijver.thm_n3_capacity_barrier_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:45:46.885087+00:00
-- url     : https://prove2.me/submissions/2d713ebf-4bf0-4a2f-86bf-52cfbdabf56a

import Mathlib.Tactic
set_option autoImplicit false

theorem solution :
    (1 : Int) * 5 * 5 = 25 ∧ (2 : Int) * 4 * 4 = 32 ∧ (25 : Int) < 32 ∧
    (4 : Int) * 4 < 7 * 3 ∧ (7 : Int) < 2 * 4 := by norm_num
