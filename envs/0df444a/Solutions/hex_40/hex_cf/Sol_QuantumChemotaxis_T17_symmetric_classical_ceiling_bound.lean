-- Prove2me | solution 1 for QuantumChemotaxis.T17_symmetric_classical_ceiling_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:01:47.214472+00:00
-- url     : https://prove2.me/submissions/1b8ae91b-c28c-48c6-bdbd-59f8234fc943

import Mathlib.Tactic

theorem solution (u : Int) (hu : 0 ≤ u) :
    27 * ((u * (u + 2)) * (u * (u + 2))) ≤
    4 * (((1 + u) * (1 + u)) * (((1 + u) * (1 + u)) * ((1 + u) * (1 + u)))) := by
  have : 4 * (((1 + u) * (1 + u)) * (((1 + u) * (1 + u)) * ((1 + u) * (1 + u)))) -
    27 * ((u * (u + 2)) * (u * (u + 2))) =
    ((u * u + 2 * u - 2) * (u * u + 2 * u - 2)) * (4 * (u * u) + 8 * u + 1) := by ring
  nlinarith [mul_nonneg (sq_nonneg (u * u + 2 * u - 2)) (by positivity : (0:Int) ≤ 4 * (u * u) + 8 * u + 1)]
