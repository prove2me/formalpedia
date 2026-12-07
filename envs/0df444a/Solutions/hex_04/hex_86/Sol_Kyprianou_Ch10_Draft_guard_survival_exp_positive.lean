-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_survival_exp_positive
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T09:04:00.656012+00:00
-- url     : https://prove2.me/submissions/41c478f0-71c1-432b-b257-62de3d97b2ad


import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open Filter
theorem solution :
    ∀ (q x : ℝ), 0 < q → 0 < x →
      Kyprianou.Ch10.Wormhole.R5.killingLaplaceTransform q x < 1 := by
  intro q x hq hx
  unfold Kyprianou.Ch10.Wormhole.R5.killingLaplaceTransform
  unfold Kyprianou.Ch10.Wormhole.R5.killingLaplaceExponent
  apply Real.exp_lt_one_iff.2
  have hmul : 0 < q * x := mul_pos hq hx
  linarith
