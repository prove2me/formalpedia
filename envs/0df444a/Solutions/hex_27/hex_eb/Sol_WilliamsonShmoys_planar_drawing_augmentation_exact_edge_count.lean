-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_augmentation_exact_edge_count
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-26T04:44:09.120231+00:00
-- url     : https://prove2.me/submissions/1e6265ca-c750-463f-bef3-398bbf45cd21

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_35.hex_a0.Thm_WilliamsonShmoys_maximal_planar_drawing_extension_finite_v2
import Theorems.hex_32.hex_27.Thm_WilliamsonShmoys_maximal_planar_drawing_edge_count_topological_v2

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (T : SimpleGraph V)
    (hT : WilliamsonShmoys.HasPlanarDrawingOn T)
    (hV : 3 <= Fintype.card V) :
    Exists fun U : SimpleGraph V =>
      And (LE.le T U)
        (And (WilliamsonShmoys.HasPlanarDrawingOn U)
          (U.edgeSet.ncard = 3 * Fintype.card V - 6)) := by
  obtain ⟨U, hTU, hU, hmax⟩ :=
    WilliamsonShmoys.maximal_planar_drawing_extension_finite_v2 T hT
  exact ⟨U, hTU, hU,
    WilliamsonShmoys.maximal_planar_drawing_edge_count_topological_v2 U hU hmax hV⟩
