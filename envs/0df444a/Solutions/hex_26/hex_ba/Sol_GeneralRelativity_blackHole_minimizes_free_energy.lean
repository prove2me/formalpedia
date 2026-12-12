-- Prove2me | solution 1 for GeneralRelativity.blackHole_minimizes_free_energy
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-11T23:03:07.414794+00:00
-- url     : https://prove2.me/submissions/c1a1538f-8e1e-45a4-94e9-426d3e9be1e2

import Mathlib
import Definitions.hex_8e.hex_5e.Def_GeometricThermodynamics

open GeneralRelativity in
theorem _root_.solution (K J0 : Real) (hK : K < 0) (hJ0 : 0 < J0) :
    landauFreeEnergy 0 0 0 K 0 0 0 J0 < landauFreeEnergy 0 0 0 K 0 0 J0 J0 := by
  unfold landauFreeEnergy
  have hsq : 0 < J0 ^ 2 := by nlinarith [hJ0]
  nlinarith [hK, hsq]
