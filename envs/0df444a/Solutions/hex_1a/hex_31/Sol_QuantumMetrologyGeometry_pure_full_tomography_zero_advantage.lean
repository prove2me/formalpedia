-- Prove2me | solution 1 for QuantumMetrologyGeometry.pure_full_tomography_zero_advantage
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:23:58.342386+00:00
-- url     : https://prove2.me/submissions/8c72945c-ff3b-4293-89ed-b0d94ce17528

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Int
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
open QuantumMetrologyGeometry

theorem solution (d : Int) :
    let p := 2 * (d - 1)
    p * p = (d - 1) * (4 * (d - 1)) ∧ p + p = 4 * (d - 1) := by
  intro p; simp only [p]; constructor <;> ring
