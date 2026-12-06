-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_minimal_mechanism_psi
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T06:53:17.538503+00:00
-- url     : https://prove2.me/submissions/af9e8a82-c092-4f23-9547-c3f6ca8f1539

import Definitions.hex_7f.hex_0c.Def_Kyprianou_Ch10_Wormhole
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (kappa : ℝ≥0) (theta : ℝ≥0),
      Kyprianou.Ch10.Wormhole.minimalMechanismPsi kappa theta = -(kappa : ℝ) * (theta : ℝ) := by
  intro kappa theta
  simp [Kyprianou.Ch10.Wormhole.minimalMechanismPsi]
