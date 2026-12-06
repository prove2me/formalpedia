-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_minimal_mechanism_slope_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T07:08:21.706993+00:00
-- url     : https://prove2.me/submissions/08bed9be-f072-4a8d-a22b-b2f50c0e2910

import Definitions.hex_7f.hex_0c.Def_Kyprianou_Ch10_Wormhole
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (kappa theta : ℝ≥0), 0 < theta →
      (Kyprianou.Ch10.Wormhole.minimalMechanismPsi kappa theta
          - Kyprianou.Ch10.Wormhole.minimalMechanismPsi kappa 0) / (theta : ℝ) = -(kappa : ℝ) := by
  intro kappa theta hθ
  have hθne : (theta : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hθ)
  simp only [Kyprianou.Ch10.Wormhole.minimalMechanismPsi]
  rw [div_eq_iff hθne]
  simp only [NNReal.coe_zero]
  ring
