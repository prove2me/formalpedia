-- Prove2me | solution 2 for QuantumMetrologyGeometry.balanced_ancilla_d_fold_advantage
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:32:30.863898+00:00
-- url     : https://prove2.me/submissions/6be994d5-1d97-4238-9be5-152fb0943322

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution
    (d a b : Int) (hd : 2 ≤ d) (ha : 0 < a) (hab : a < b) :
    0 < 2 * (b - a) + d * d * a ∧
    2 * (b - a) + d * d * a < d * ((d - 2) * a + 2 * b) ∧
    d * ((d - 2) * a + 2 * b) - (2 * (b - a) + d * d * a) = 2 * (d - 1) * (b - a) := by
  have hd2a : 0 < d * d * a := Int.mul_pos (Int.mul_pos (by omega) (by omega)) ha
  have hpos : 0 < 2 * (d - 1) * (b - a) := Int.mul_pos (by omega) (by omega)
  refine ⟨by omega, by grind, by grind⟩
