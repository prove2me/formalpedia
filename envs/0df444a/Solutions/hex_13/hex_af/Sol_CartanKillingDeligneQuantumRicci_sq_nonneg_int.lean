-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:18:52.646287+00:00
-- url     : https://prove2.me/submissions/c324a6cb-b971-44fc-bda3-b42980bf6245

import Mathlib.Tactic.Positivity
theorem solution (x : Int) : x * x ≥ 0 := mul_self_nonneg x
