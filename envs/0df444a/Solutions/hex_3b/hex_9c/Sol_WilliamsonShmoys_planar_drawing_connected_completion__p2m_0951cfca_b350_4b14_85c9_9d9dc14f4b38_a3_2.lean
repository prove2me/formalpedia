-- Prove2me | solution 2 for WilliamsonShmoys.planar_drawing_connected_completion__p2m_0951cfca_b350_4b14_85c9_9d9dc14f4b38_a3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-24T05:41:13.501927+00:00
-- url     : https://prove2.me/submissions/6a211607-5ac1-4056-ba88-4ad235f8b53c

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_89.hex_8d.Thm_WilliamsonShmoys_planar_edge_count_upper_bound_ef555edc
import Theorems.hex_90.hex_59.Thm_WilliamsonShmoys_maximal_planar_drawingOn_connected
import Theorems.hex_e5.hex_e4.Thm_WilliamsonShmoys_maximal_planar_edge_count_for_edge_bound_ef555edc
import Theorems.hex_97.hex_cd.Thm_WilliamsonShmoys_exists_maximal_planar_supergraph_for_edge_bound_ef555edc
import Theorems.hex_6a.hex_fa.Thm_WilliamsonShmoys_planar_edge_extension_of_disconnected_drawing
import Theorems.hex_78.hex_2e.Thm_WilliamsonShmoys_planar_drawing_extension_for_edge_bound_ef555edc
import Theorems.hex_a8.hex_6a.Thm_WilliamsonShmoys_planar_drawing_add_edge_for_unreachable_pair__p2m_70e8c091_7bdb_4671_99d7_abbf72db95dd_a1
import Theorems.hex_d5.hex_11.Thm_WilliamsonShmoys_exists_connected_supergraph_of_strict_extension

set_option autoImplicit false
open WilliamsonShmoys
open scoped BigOperators

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (J : SimpleGraph V) (hJ : WilliamsonShmoys.HasPlanarDrawingOn J) :
    letI : ∀ K : SimpleGraph V, DecidableRel K.Adj :=
      fun K => Classical.decRel K.Adj
    ∃ H : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn H ∧
      (∀ u v : V, Nonempty (H.Walk u v)) ∧
      J.edgeFinset ⊆ H.edgeFinset := by
  classical
  by_cases hne : Nonempty V
  · obtain ⟨C, hGC, ⟨-, hC⟩, hconnC⟩ := WilliamsonShmoys.exists_connected_supergraph_of_strict_extension J
      (fun X0 => J ≤ X0 ∧ WilliamsonShmoys.HasPlanarDrawingOn X0) ⟨le_rfl, hJ⟩ (by
        rintro X0 - ⟨hGX, hX⟩ hnc
        obtain ⟨a, b, hab⟩ : ∃ a b, ¬ X0.Reachable a b := by
          by_contra hc
          push_neg at hc
          exact hnc ⟨hc⟩
        obtain ⟨K1, hXK, hK1⟩ := WilliamsonShmoys.planar_drawing_add_edge_for_unreachable_pair__p2m_70e8c091_7bdb_4671_99d7_abbf72db95dd_a1 X0 hX a b hab
        exact ⟨K1, hXK, hGX.trans hXK.le, hK1⟩)
    exact ⟨C, hC, fun u v => hconnC.preconnected u v, SimpleGraph.edgeFinset_subset_edgeFinset.mpr hGC⟩
  · exact ⟨J, hJ, fun u => absurd ⟨u⟩ hne, subset_refl _⟩
