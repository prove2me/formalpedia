-- Prove2me | solution 1 for WilliamsonShmoys.maximal_planar_drawing_edge_count_planar_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-27T11:05:56.019428+00:00
-- url     : https://prove2.me/submissions/4c238a97-33d7-461f-bb12-605ee19f7812

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_65.hex_1c.Thm_WilliamsonShmoys_planar_edge_bound_connected_drawing
import Theorems.hex_3d.hex_b6.Thm_WilliamsonShmoys_planar_drawing_restrict_induced
import Theorems.hex_51.hex_d7.Thm_WilliamsonShmoys_planar_edge_bound_from_connected_induced_components

set_option autoImplicit false

open WilliamsonShmoys

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn K) :
    K.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by
  classical
  apply WilliamsonShmoys.planar_edge_bound_from_connected_induced_components K hV
  intro W hFW hW hconn
  letI : Fintype W := hFW
  have hdrawW : WilliamsonShmoys.HasPlanarDrawingOn (K.induce W) :=
    WilliamsonShmoys.planar_drawing_restrict_induced K hdraw W hFW
  exact WilliamsonShmoys.planar_edge_bound_connected_drawing
    (K.induce W) hW hdrawW hconn