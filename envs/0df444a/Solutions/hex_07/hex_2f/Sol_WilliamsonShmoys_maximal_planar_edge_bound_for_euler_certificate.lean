-- Prove2me | solution 1 for WilliamsonShmoys.maximal_planar_edge_bound_for_euler_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-27T22:37:12.671617+00:00
-- url     : https://prove2.me/submissions/9c288ae0-3a9d-445b-8703-eed949075610

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_d8.hex_9d.Thm_WilliamsonShmoys_maximal_planar_euler_certificate
import Theorems.hex_b5.hex_f5.Thm_WilliamsonShmoys_euler_certificate_edge_bound

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hV : 3 <= Fintype.card V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hmax : forall L : SimpleGraph V, K <= L ->
      WilliamsonShmoys.HasPlanarDrawingOn L -> L = K) :
    3 * Fintype.card V <= K.edgeSet.ncard + 6 := by
  obtain ⟨f, hEuler, hIncidence⟩ :=
    WilliamsonShmoys.maximal_planar_euler_certificate K hV hK hmax
  exact WilliamsonShmoys.euler_certificate_edge_bound K f hEuler hIncidence