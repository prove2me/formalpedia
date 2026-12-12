-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm03_Cn_short_scalars_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:05:44.110647+00:00
-- url     : https://prove2.me/submissions/e0c7b85a-af6c-4ba2-a53f-04bb76959aed

import Mathlib.Tactic.Linarith
theorem solution (n : Int) (hn : 3 ≤ n) :
    0 < 9 * n - 11 ∧ 0 < 9 * n - 5 ∧ 0 < 5 * n - 1 ∧
    4 * (n * (n + 1)) > 16 := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  nlinarith
