-- Prove2me | solution 1 for QuantumMetrologyGeometry.intAbs_add_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:25:34.680309+00:00
-- url     : https://prove2.me/submissions/fb292217-b987-4a55-9c92-126fb896193a

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (x y : Int) : intAbs (x + y) ≤ intAbs x + intAbs y := by
  unfold intAbs
  split <;> split <;> split <;> omega
