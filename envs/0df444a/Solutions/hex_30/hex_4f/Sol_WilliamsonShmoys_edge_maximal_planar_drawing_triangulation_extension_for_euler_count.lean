-- Prove2me | solution 1 for WilliamsonShmoys.edge_maximal_planar_drawing_triangulation_extension_for_euler_count
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-26T11:04:11.208716+00:00
-- url     : https://prove2.me/submissions/cadd47a1-5c18-4125-8f19-f76de8b8225c

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_03.hex_21.Thm_WilliamsonShmoys_exists_edge_maximal_planar_drawing_supergraph_v2
import Theorems.hex_75.hex_f7.Thm_WilliamsonShmoys_edge_maximal_planar_drawing_has_euler_edge_count_v2

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hV : 3 ≤ Fintype.card V) :
    ∃ L : SimpleGraph V,
      K ≤ L ∧
      WilliamsonShmoys.HasPlanarDrawingOn L ∧
      L.edgeSet.ncard + 6 = 3 * Fintype.card V := by
  obtain ⟨L, hKL, hL, hmax⟩ :=
    WilliamsonShmoys.exists_edge_maximal_planar_drawing_supergraph_v2 K hK
  exact ⟨L, hKL, hL,
    WilliamsonShmoys.edge_maximal_planar_drawing_has_euler_edge_count_v2 L hL hmax hV⟩
