-- Prove2me | solution 1 for WilliamsonShmoys.connected_planar_edge_bound_retry3
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-27T23:16:40.298647+00:00
-- url     : https://prove2.me/submissions/dc485fe7-6a1f-4986-a8e9-8a5a6ae85988

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_57.hex_97.Thm_WilliamsonShmoys_planar_drawing_face_accounting
import Theorems.hex_12.hex_08.Thm_WilliamsonShmoys_face_accounting_implies_edge_bound
set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hConn : G.Connected)
    (hCard : 3 ≤ Fintype.card V) :
    G.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by
  obtain ⟨f, b, hEuler, hIncidences, hFaceLength⟩ :=
    WilliamsonShmoys.planar_drawing_face_accounting G hDraw hConn hCard
  exact WilliamsonShmoys.face_accounting_implies_edge_bound G
    ⟨f, b, hEuler, hIncidences, hFaceLength⟩