-- Prove2me | solution 2 for WilliamsonShmoys.maximal_planar_drawing_has_triangular_map__p2m_fe860f1c_6599_42e8_850c_50d6abf755f9_a12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:37:27.566845+00:00
-- url     : https://prove2.me/submissions/17a17a16-5a88-4aaf-b6f8-6510724fea34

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
