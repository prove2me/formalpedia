-- Prove2me | solution 1 for WilliamsonShmoys.maximal_planar_drawing_has_exact_edge_count_eb48bd77
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-27T23:24:55.432374+00:00
-- url     : https://prove2.me/submissions/104fa01b-ec8d-4d98-abcc-3dee64fe48c2

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_ef.hex_b0.Thm_WilliamsonShmoys_planar_drawing_completion_exact_count
import Theorems.hex_58.hex_3b.Thm_WilliamsonShmoys_maximal_drawable_supergraph_eq

open WilliamsonShmoys
set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V)
    (hDraw : HasPlanarDrawingOn L)
    (hCard : 3 ≤ Fintype.card V)
    (hMax : ∀ M : SimpleGraph V, L.edgeSet ⊂ M.edgeSet → ¬ HasPlanarDrawingOn M) :
    L.edgeSet.ncard + 6 = 3 * Fintype.card V := by
  obtain ⟨K, hLK, hKDraw, hKCount⟩ :=
    WilliamsonShmoys.planar_drawing_completion_exact_count L hDraw hCard
  have hEq := WilliamsonShmoys.maximal_drawable_supergraph_eq L K hDraw hMax hLK hKDraw
  simpa [hEq] using hKCount