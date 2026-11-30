-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_edge_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-25T23:15:26.066057+00:00
-- url     : https://prove2.me/submissions/f30f2e88-6b66-4aa1-b887-50de7b6254e6

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_06.hex_d1.Thm_WilliamsonShmoys_planar_drawing_edge_upper_bound_of_connected
import Theorems.hex_19.hex_49.Thm_WilliamsonShmoys_planar_drawing_connected_supergraph

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hV : 3 <= Fintype.card V) :
    G.edgeSet.ncard <= 3 * Fintype.card V - 6 := by
  classical
  obtain ⟨H, hcard, hconn, hHD⟩ :=
    WilliamsonShmoys.planar_drawing_connected_supergraph G hG hV
  exact hcard.trans
    (WilliamsonShmoys.planar_drawing_edge_upper_bound_of_connected H hHD hV hconn)