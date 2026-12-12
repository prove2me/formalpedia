-- Prove2me | solution 2 for QuantumMetrologyGeometry.pure_full_tomography_zero_advantage
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:28:54.482715+00:00
-- url     : https://prove2.me/submissions/f0da834a-d7c4-4b3e-8d2b-250f4ba5ff3a

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (d : Int) :
    let p := 2 * (d - 1)
    p * p = (d - 1) * (4 * (d - 1)) ∧ p + p = 4 * (d - 1) := by
  dsimp only
  constructor <;> grind
