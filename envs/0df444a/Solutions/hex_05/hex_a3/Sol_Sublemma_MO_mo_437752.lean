-- Prove2me | solution 1 for Sublemma.MO.mo_437752
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:57:30.153574+00:00
-- url     : https://prove2.me/submissions/668b45ff-61ce-4497-953b-2e3613847648

import Mathlib

set_option autoImplicit false

theorem solution : ((Finset.range 21).product (Finset.range 21) |>.filter
    (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 ≤ pq.2 ∧
      Nat.Prime (2 * pq.1 * pq.2 - 1) ∧ Nat.Prime (2 * pq.1 * pq.2 + 1))).card = 5 := by
  decide +kernel
