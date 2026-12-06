-- Prove2me | solution 2 for WilliamsonShmoys.disconnected_planar_strict_extension__p2m_24141c0a_e101_43b3_b89f_9504b9363753_a1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:53:38.895416+00:00
-- url     : https://prove2.me/submissions/73d2d57c-e5b8-4fdd-b855-3380b81635d1

import Theorems.hex_2c.hex_f2.Thm_WilliamsonShmoys_planar_drawing_add_edge_of_not_connected
import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hplanar : HasPlanarDrawingOn G)
    (hV : 0 < Fintype.card V)
    (hdisconnected : ¬ G.Connected) :
    ∃ K : SimpleGraph V,
      G ≤ K ∧ K ≠ G ∧ HasPlanarDrawingOn K := by
  exact (_root_.WilliamsonShmoys.planar_drawing_add_edge_of_not_connected G hplanar hV hdisconnected)
