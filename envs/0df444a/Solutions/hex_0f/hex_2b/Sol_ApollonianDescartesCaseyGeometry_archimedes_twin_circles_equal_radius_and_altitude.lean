-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.archimedes_twin_circles_equal_radius_and_altitude
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:17:26.816094+00:00
-- url     : https://prove2.me/submissions/aeff5c17-c6d8-456a-8657-2faf8e2fe7df

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution (a b : Int) :
    let S := a + b;
    let rA := a * b;
    let xL := 2 * a * S - rA;
    let yL2 := 4 * a ^ 2 * b * S;
    let xR := 2 * a * S + rA;
    let yR2 := 4 * a * b ^ 2 * S;
    (xL - a * S) ^ 2 + yL2 = (a * S + rA) ^ 2 ∧
    (xL - S ^ 2) ^ 2 + yL2 = (S ^ 2 - rA) ^ 2 ∧
    (xR - (2 * a + b) * S) ^ 2 + yR2 = (b * S + rA) ^ 2 ∧
    (xR - S ^ 2) ^ 2 + yR2 = (S ^ 2 - rA) ^ 2 ∧
    yL2 + yR2 = 4 * a * b * S ^ 2 := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩
