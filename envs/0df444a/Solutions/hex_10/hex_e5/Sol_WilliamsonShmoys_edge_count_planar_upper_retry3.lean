-- Prove2me | solution 1 for WilliamsonShmoys.edge_count_planar_upper_retry3
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-28T15:07:44.57066+00:00
-- url     : https://prove2.me/submissions/a779d894-8a7f-43ac-a5a8-03f60cd7ded4

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_77.hex_23.Thm_WilliamsonShmoys_edge_count_planar_upper_retry3_exists_maximal_supergraph
import Theorems.hex_25.hex_65.Thm_WilliamsonShmoys_edge_count_planar_upper_retry3_maximal_edge_bound

open WilliamsonShmoys

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hDraw : HasPlanarDrawingOn G)
    (hCard : 3 ≤ Fintype.card V) :
    G.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by
  obtain ⟨H, hGH, hHDraw, hHmax, hEdges⟩ :=
    WilliamsonShmoys.edge_count_planar_upper_retry3_exists_maximal_supergraph
      G hDraw
  have hBound :=
    WilliamsonShmoys.edge_count_planar_upper_retry3_maximal_edge_bound
      H hHDraw hCard hHmax
  exact le_trans hEdges hBound