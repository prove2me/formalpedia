-- Prove2me | solution 2 for WilliamsonShmoys.planar_drawing_euler_edge_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-28T10:23:14.643111+00:00
-- url     : https://prove2.me/submissions/80d1375b-1cef-4110-b02b-90ca2f8bde09
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_77.hex_ed.Thm_WilliamsonShmoys_connected_planar_drawing_edge_bound_v2
import Theorems.hex_fe.hex_6d.Thm_WilliamsonShmoys_planar_drawing_connected_augmentation_v3

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V) (hV : 3 <= Fintype.card V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K) :
    K.edgeSet.ncard + 6 <= 3 * Fintype.card V := by
  obtain ⟨H, hsub, hcard, hconn, hplanar⟩ :=
    WilliamsonShmoys.planar_drawing_connected_augmentation_v3 K hV hK
  have hbound :=
    WilliamsonShmoys.connected_planar_drawing_edge_bound_v2 H hV hconn hplanar
  omega
