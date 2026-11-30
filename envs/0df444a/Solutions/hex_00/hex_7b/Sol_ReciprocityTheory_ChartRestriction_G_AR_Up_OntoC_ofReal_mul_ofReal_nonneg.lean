-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC.ofReal_mul_ofReal_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T09:00:02.195027+00:00
-- url     : https://prove2.me/submissions/96e2c2d8-5132-4109-96b8-3d21e7155912

import Mathlib.Data.ENNReal.Real


set_option autoImplicit false

theorem solution {a b : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a * ENNReal.ofReal b = ENNReal.ofReal (a * b) := by
  rw [ENNReal.ofReal_mul ha]
