-- Prove2me | solution 1 for WilliamsonShmoys.planar_extension_to_triangulation__p2m_75470aa8_21fb_4723_a0a9_53d10a7cd9b1_a1
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-11-01T17:06:55.360507+00:00
-- url     : https://prove2.me/submissions/bd085666-0891-4679-8b59-02c85ff475f1

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_f1.hex_c7.Thm_WilliamsonShmoys_planar_maximal_extension__p2m_2f35ea45_99df_4cf1_95b2_81f89b32ddea_a1
import Theorems.hex_34.hex_ce.Thm_WilliamsonShmoys_maximal_planar_edge_count__p2m_2f35ea45_99df_4cf1_95b2_81f89b32ddea_a1

open WilliamsonShmoys
set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) (hH : HasPlanarDrawingOn H)
    (hn : 3 <= Fintype.card V) :
    ∃ K : SimpleGraph V, H ≤ K ∧ HasPlanarDrawingOn K ∧
      (letI : DecidableRel K.Adj := Classical.decRel _
       K.edgeFinset.card = 3 * Fintype.card V - 6) := by
  obtain ⟨K, hHK, hK, hmax⟩ :=
    WilliamsonShmoys.planar_maximal_extension__p2m_2f35ea45_99df_4cf1_95b2_81f89b32ddea_a1
      H hH hn
  exact ⟨K, hHK, hK,
    WilliamsonShmoys.maximal_planar_edge_count__p2m_2f35ea45_99df_4cf1_95b2_81f89b32ddea_a1
      K hK hmax hn⟩