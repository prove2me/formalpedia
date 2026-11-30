-- Prove2me | solution 2 for WilliamsonShmoys.simple_planar_drawing_edge_count_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-29T10:09:31.750878+00:00
-- url     : https://prove2.me/submissions/88a58697-d7b1-49be-83f4-16b54582d5b7

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_c6.hex_1b.Thm_WilliamsonShmoys_planar_edge_count_upper_bound_for_edge_maximal_graph

set_option autoImplicit false
theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G) :
    G.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by
  first
  | exact _root_.WilliamsonShmoys.planar_edge_count_upper_bound_for_edge_maximal_graph
  | (apply _root_.WilliamsonShmoys.planar_edge_count_upper_bound_for_edge_maximal_graph <;> assumption)
  | (intros; apply _root_.WilliamsonShmoys.planar_edge_count_upper_bound_for_edge_maximal_graph <;> assumption)
