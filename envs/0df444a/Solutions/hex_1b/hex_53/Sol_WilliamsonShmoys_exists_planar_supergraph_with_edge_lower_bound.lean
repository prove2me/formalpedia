-- Prove2me | solution 1 for WilliamsonShmoys.exists_planar_supergraph_with_edge_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-28T06:20:54.861988+00:00
-- url     : https://prove2.me/submissions/c2af857e-34cf-45d8-9430-cf5a9aaa2c4f

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_28.hex_08.Thm_WilliamsonShmoys_exists_maximal_planar_supergraph_1b538d07
import Theorems.hex_d2.hex_0f.Thm_WilliamsonShmoys_maximal_planar_edge_lower_bound_1b538d07

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (J : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hJ : WilliamsonShmoys.HasPlanarDrawingOn J) :
    ∃ K : SimpleGraph V,
      J ≤ K ∧
      WilliamsonShmoys.HasPlanarDrawingOn K ∧
      3 * Fintype.card V - 6 ≤ K.edgeSet.ncard := by
  obtain ⟨K, hJK, hK, hmax⟩ :=
    WilliamsonShmoys.exists_maximal_planar_supergraph_1b538d07 J hJ
  exact ⟨K, hJK, hK,
    WilliamsonShmoys.maximal_planar_edge_lower_bound_1b538d07 K hV hK hmax⟩