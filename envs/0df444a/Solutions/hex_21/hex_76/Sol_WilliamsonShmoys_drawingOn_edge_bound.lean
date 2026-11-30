-- Prove2me | solution 1 for WilliamsonShmoys.drawingOn_edge_bound
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-26T22:22:40.08945+00:00
-- url     : https://prove2.me/submissions/2590f032-b7e6-4f9e-8848-a422b1a263b4

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_a7.hex_84.Thm_WilliamsonShmoys_drawingOn_face_count_bounds
set_option autoImplicit false

open WilliamsonShmoys

theorem solution {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hconn : G.Connected)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hcard : 3 ≤ Fintype.card V) :
    G.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by
  obtain ⟨f, hEuler, hface⟩ :=
    WilliamsonShmoys.drawingOn_face_count_bounds G hconn hdraw hcard
  omega