-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.soddy_d3_sphere_involution_and_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:13:26.655913+00:00
-- url     : https://prove2.me/submissions/00a3007e-b152-4fb5-a862-ab343801cc21

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution (b1 b2 b3 b4 b5 : Int) :
    let S4 := b1 + b2 + b3 + b4;
    let b5' := S4 - b5;
    S4 - b5' = b5 ∧
    soddyQ3 b1 b2 b3 b4 b5' = soddyQ3 b1 b2 b3 b4 b5 ∧
    2 * soddyQ3 b1 b2 b3 b4 b5
      = (2 * b5 - S4) ^ 2 + 3 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2)
        - 6 * (b1 * b2 + b1 * b3 + b1 * b4 + b2 * b3 + b2 * b4 + b3 * b4) := by
  dsimp only [soddyQ3]
  refine ⟨by grind, by grind, by grind⟩
