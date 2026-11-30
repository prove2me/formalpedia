-- Prove2me | solution 1 for WilliamsonShmoys.maximal_planar_drawing_has_triangular_map__p2m_69f7c61b_c390_4365_9e4f_b0c1ff980885_a2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:37:30.220199+00:00
-- url     : https://prove2.me/submissions/5cd08f2d-b837-4ecb-bd7a-1befab192812

import Definitions.hex_fc.hex_ee.Def_PlanarTri_3c_Drawings
import Definitions.hex_6f.hex_5c.Def_WilliamsonShmoys_TriangularMap
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hV : 3 ≤ Fintype.card V)
    (hMax : ∀ M : SimpleGraph V, H ≤ M → WilliamsonShmoys.HasPlanarDrawingOn M → M = H) :
    ∃ (F : Type) (instF : Fintype F),
      Nonempty (@WilliamsonShmoys.TriangularMap V ‹Fintype V› H F instF) :=
  WSPlanar.maximal_triangular H hH hV hMax
