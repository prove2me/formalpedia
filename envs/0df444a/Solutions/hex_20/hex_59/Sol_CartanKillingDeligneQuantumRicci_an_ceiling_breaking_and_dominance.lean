-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.an_ceiling_breaking_and_dominance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:31:48.243882+00:00
-- url     : https://prove2.me/submissions/3edb3ba6-3a7f-4a82-8825-c40c7cddd39e

import Mathlib

theorem solution (n : Int) (hn : n ≥ 2) :
    let V := n * (n + 1)
    (n - 2) * V < (n - 2) * V + 4 ∧
    (n - 2) * V + 4 < (3 * n - 4) * V ∧
    (3 * n - 4) * V < 3 * n * V ∧
    n - 2 < 5 * n - 6 ∧
    (n - 2 = 0 ↔ n = 2) := by
  intro V
  have h : 0 < V := by positivity
  refine ⟨by linarith, ?_, ?_, by linarith, by omega⟩
  · nlinarith
  · nlinarith
