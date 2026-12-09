-- Prove2me | solution 1 for Z2LgtCmiV2.cert_rect3x2_gauge_lattice_and_stabilizer_exponents
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:11:15.625963+00:00
-- url     : https://prove2.me/submissions/4c68437c-3180-4279-81fb-15b3bda37b31

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem solution :
    checkAllRectStarPlaqEven 3 2 = true ∧
    checkAllRectEdgesDeg2 3 2 = true ∧
    evalCMIExp stabALExponents = [0, 0, 2, 0, 0] ∧
    evalCMIExp stabColExponents = [2, 1, 1, 2] := by
  decide
