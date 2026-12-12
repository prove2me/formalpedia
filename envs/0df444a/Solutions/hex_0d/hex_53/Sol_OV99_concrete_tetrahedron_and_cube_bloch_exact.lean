-- Prove2me | solution 1 for OV99.concrete_tetrahedron_and_cube_bloch_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:00:02.416409+00:00
-- url     : https://prove2.me/submissions/81efb503-6d18-4a99-b368-1a8e3f071c20

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution :
    dipole tetraBloch = Vec3.zero ∧
    QT9 tetraBloch 3 = 0 ∧
    E2_list tetraBloch = -6 ∧
    E4_4 ⟨1, 1, 1⟩ ⟨1, -1, -1⟩ ⟨-1, 1, -1⟩ ⟨-1, -1, 1⟩ = 3 ∧
    dipole cubeBloch = Vec3.zero ∧
    frobSq3 (quad3Entry cubeBloch 3) = 0 ∧
    E2_list cubeBloch = -12 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
