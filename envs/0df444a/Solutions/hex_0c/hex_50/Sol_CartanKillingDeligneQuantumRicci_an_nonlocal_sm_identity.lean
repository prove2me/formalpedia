-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.an_nonlocal_sm_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:17:37.950286+00:00
-- url     : https://prove2.me/submissions/d4225f8c-cafd-4e59-97a8-fcf54d5da0a1

import Mathlib.Tactic.Ring
theorem solution (n : Int) :
    let V := n * (n + 1)
    let r := 2 * (n - 1)
    let smNum := n * n + n - 1
    let den := 2 * n * (n + 1) * (n - 1)
    r * smNum = (V - 1) * (2 * (n - 1)) ∧
    V * (r * smNum) = (V - 1) * den := by
  intro V r smNum den
  simp only [V, r, smNum, den]
  constructor <;> ring
