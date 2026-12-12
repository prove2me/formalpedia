-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.descartes_d2_vieta_involution_and_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:12:53.456937+00:00
-- url     : https://prove2.me/submissions/58515205-65b7-4607-ab78-fde3725586ba

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution (b1 b2 b3 b4 : Int) :
    let b4' := 2 * (b1 + b2 + b3) - b4;
    2 * (b1 + b2 + b3) - b4' = b4 ∧
    descartesQ2 b1 b2 b3 b4' = descartesQ2 b1 b2 b3 b4 ∧
    b4 * b4' + descartesQ2 b1 b2 b3 b4 = 2 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) - (b1 + b2 + b3) ^ 2 ∧
    descartesQ2 b1 b2 b3 b4 = (b4 - (b1 + b2 + b3)) ^ 2 - 4 * (b1 * b2 + b2 * b3 + b3 * b1) := by
  dsimp only [descartesQ2]
  refine ⟨by grind, by grind, by grind, by grind⟩
