-- Prove2me | solution 1 for QuantumMetrologyGeometry.balanced_ancilla_d_fold_advantage
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:29:57.390406+00:00
-- url     : https://prove2.me/submissions/5d28399a-1552-4426-942d-40819d879678

import Mathlib
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution
    (d a b : Int) (hd : 2 ≤ d) (ha : 0 < a) (hab : a < b) :
    0 < 2 * (b - a) + d * d * a ∧
    2 * (b - a) + d * d * a < d * ((d - 2) * a + 2 * b) ∧
    d * ((d - 2) * a + 2 * b) - (2 * (b - a) + d * d * a) = 2 * (d - 1) * (b - a) := by
  refine ⟨by nlinarith [mul_pos ha ha], ?_, by ring⟩
  nlinarith [mul_pos (show (0:Int) < d - 1 by omega) (show (0:Int) < b - a by omega)]
