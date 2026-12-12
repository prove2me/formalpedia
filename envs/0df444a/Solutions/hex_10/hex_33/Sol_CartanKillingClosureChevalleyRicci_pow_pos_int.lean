-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.pow_pos_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:03:16.65848+00:00
-- url     : https://prove2.me/submissions/cad22ded-cb2c-4f24-adf6-0a3866e694a1

import Mathlib.Tactic.Positivity
theorem solution {a : Int} (ha : 0 < a) : ∀ k : Nat, 0 < a ^ k := by
  intro k; positivity
