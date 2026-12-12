-- Prove2me | solution 1 for StabilizerExtentGeometry.d2_phase_boundary_continuity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:04:26.817271+00:00
-- url     : https://prove2.me/submissions/b8eac3cd-2d4c-4b5c-bfbe-82b33991f41c

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution :
    ((-4 : Int) + 3 * 2 = 2) ∧ (3 + 3 * (-1 : Int) = 0) ∧
    ((-4 : Int) + 2 * 2 = 0) ∧ (3 + 2 * (-1 : Int) = 1) ∧
    (2 + 2 * (-1 : Int) = 0) ∧ ((-1 : Int) + 2 * 1 = 1) := by
  decide
