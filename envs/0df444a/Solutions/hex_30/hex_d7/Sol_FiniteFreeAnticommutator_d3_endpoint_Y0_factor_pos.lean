-- Prove2me | solution 1 for FiniteFreeAnticommutator.d3_endpoint_Y0_factor_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:40:43.315361+00:00
-- url     : https://prove2.me/submissions/6e907bfb-99e2-4d29-bb87-4929462fc416

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem solution (ta u : Int) (hta : 1 ≤ ta) (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    ta * (3 - u * u) - 2 * u = (ta - 1) * (3 - u * u) + (1 - u) * (3 + u) ∧
    0 ≤ ta * (3 - u * u) - 2 * u := by
  have h1 : 0 ≤ 3 - u * u := by nlinarith
  have h2 : 0 ≤ (ta - 1) * (3 - u * u) := mul_nonneg (by linarith) h1
  have h3 : 0 ≤ (1 - u) * (3 + u) := mul_nonneg (by linarith) (by linarith)
  have e : ta * (3 - u * u) - 2 * u = (ta - 1) * (3 - u * u) + (1 - u) * (3 + u) := by ring
  exact ⟨e, by rw [e]; linarith⟩
