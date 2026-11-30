-- Prove2me | solution 2 for WilliamsonShmoys.connected_planar_augmentation
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-26T07:36:25.563319+00:00
-- url     : https://prove2.me/submissions/1728b5b4-9d28-4799-9221-44e11741ebd8

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_86.hex_67.Thm_WilliamsonShmoys_planar_disconnected_has_strict_supergraph_of_three_vertices
import Theorems.hex_07.hex_aa.Thm_WilliamsonShmoys_finite_planar_supergraph_maximal_connected

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G) :
    ∃ H : SimpleGraph V,
      G ≤ H ∧ H.Connected ∧ WilliamsonShmoys.HasPlanarDrawingOn H ∧
      G.edgeSet.ncard ≤ H.edgeSet.ncard := by
  have hStep : ∀ K : SimpleGraph V, G ≤ K →
      WilliamsonShmoys.HasPlanarDrawingOn K → ¬ K.Connected →
      ∃ L : SimpleGraph V, K < L ∧ WilliamsonShmoys.HasPlanarDrawingOn L := by
    intro K _ hK hKDisconnected
    exact WilliamsonShmoys.planar_disconnected_has_strict_supergraph_of_three_vertices
      K hV hK hKDisconnected
  exact WilliamsonShmoys.finite_planar_supergraph_maximal_connected G hG hStep