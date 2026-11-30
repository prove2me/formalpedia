-- Prove2me | solution 1 for WilliamsonShmoys.finite_planar_connected_completion__p2m_ae0a4a79_a73d_4cfa_8a9e_24a09f20fefd_a2
-- status  : ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-29T07:19:25.774706+00:00
-- url     : https://prove2.me/submissions/65811be6-fd4c-4659-bcab-908aa4e0af25

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Theorems.hex_1b.hex_bd.Thm_WilliamsonShmoys_planar_graph_has_triangulated_supergraph
import Theorems.hex_89.hex_8d.Thm_WilliamsonShmoys_planar_edge_count_upper_bound_ef555edc
import Theorems.hex_4d.hex_b2.Thm_WilliamsonShmoys_planar_drawing_edge_bound_components_exact
import Theorems.hex_d5.hex_11.Thm_WilliamsonShmoys_exists_connected_supergraph_of_strict_extension
import Theorems.hex_fa.hex_87.Thm_WilliamsonShmoys_connected_planar_drawing_euler_face_count_core


set_option autoImplicit false

open WilliamsonShmoys

theorem ds_aux {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V) (hD : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hd : ¬ G.Connected) : G.edgeSet.ncard + 6 < 3 * Fintype.card V := by
  classical
  by_cases h2 : 2 ≤ G.edgeSet.ncard
  · have hb := WilliamsonShmoys.planar_drawing_edge_bound_components_exact G hV hD h2
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hpre : ¬ G.Preconnected := fun h => hd ⟨h⟩
    unfold SimpleGraph.Preconnected at hpre
    push_neg at hpre
    obtain ⟨u, v, huv⟩ := hpre
    have hne2 : G.connectedComponentMk u ≠ G.connectedComponentMk v := by
      intro h; exact huv (SimpleGraph.ConnectedComponent.eq.mp h)
    haveI : Finite G.ConnectedComponent := inferInstance
    have h1 : 1 < Nat.card G.ConnectedComponent :=
      Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨_, _, hne2⟩⟩
    omega
  · have : 3 ≤ Fintype.card V := hV
    omega

theorem conn_aux {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V) (hD : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hE : G.edgeSet.ncard + 6 = 3 * Fintype.card V) : G.Connected := by
  by_contra hd
  have := ds_aux G hV hD hd
  omega

theorem cc_aux {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V) (hD : WilliamsonShmoys.HasPlanarDrawingOn G) :
    ∃ H : SimpleGraph V, G ≤ H ∧ WilliamsonShmoys.HasPlanarDrawingOn H ∧ H.Connected := by
  classical
  obtain ⟨H, h1, h2, h3⟩ := WilliamsonShmoys.exists_connected_supergraph_of_strict_extension G
    WilliamsonShmoys.HasPlanarDrawingOn hD (by
      intro K hK hPK hnc
      have hs := ds_aux K hV hPK hnc
      obtain ⟨T, hle, hT, hc⟩ := WilliamsonShmoys.planar_graph_has_triangulated_supergraph K hV hPK
      refine ⟨T, lt_of_le_of_ne hle ?_, hT⟩
      intro h; rw [← h] at hc; omega)
  exact ⟨H, h1, h2, h3⟩

theorem solution
    {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (hG : HasPlanarDrawingOn G) (hCard : 3 ≤ Fintype.card V)
    (hExtend : ∀ (H : SimpleGraph V), G ≤ H → HasPlanarDrawingOn H →
      ∀ u v : V, u ≠ v → ¬ H.Reachable u v →
        ∃ J : SimpleGraph V, H ≤ J ∧ J.Adj u v ∧ HasPlanarDrawingOn J) :
    ∃ K : SimpleGraph V, G ≤ K ∧ K.Connected ∧ HasPlanarDrawingOn K := by
  classical
  obtain ⟨H, h1, h2, h3⟩ := cc_aux G hCard hG
  exact ⟨H, h1, h3, h2⟩
