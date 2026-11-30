-- Prove2me | solution 1 for WilliamsonShmoys.exists_maximal_planar_supergraph_pair_count__p2m_4be4105c_73cc_4342_be68_e4f6ac421142_a3
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:55:01.902473+00:00
-- url     : https://prove2.me/submissions/426f1be0-71d0-416a-a03d-65b198bc43ed

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas


set_option autoImplicit false

open Classical
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H) :
    ∃ K : SimpleGraph V,
      (∀ u v, H.Adj u v → K.Adj u v) ∧
      WilliamsonShmoys.HasPlanarDrawingOn K ∧
      ∀ L : SimpleGraph V,
        (∀ u v, K.Adj u v → L.Adj u v) →
        WilliamsonShmoys.HasPlanarDrawingOn L →
        (Finset.univ.filter (fun p : V × V => L.Adj p.1 p.2)).card ≤
          (Finset.univ.filter (fun p : V × V => K.Adj p.1 p.2)).card := by
  classical
  let graphs : Set (SimpleGraph V) := {K | H ≤ K ∧ WilliamsonShmoys.HasPlanarDrawingOn K}
  let size (K : SimpleGraph V) := (Finset.univ.filter fun p : V × V => K.Adj p.1 p.2).card
  obtain ⟨K, hK, hmax⟩ := graphs.exists_max_image size (Set.toFinite _) ⟨H, le_rfl, hH⟩
  change H ≤ K ∧ WilliamsonShmoys.HasPlanarDrawingOn K at hK
  refine ⟨K, hK.1, hK.2, ?_⟩
  intro L hKL hL
  exact hmax L ⟨hK.1.trans hKL, hL⟩

