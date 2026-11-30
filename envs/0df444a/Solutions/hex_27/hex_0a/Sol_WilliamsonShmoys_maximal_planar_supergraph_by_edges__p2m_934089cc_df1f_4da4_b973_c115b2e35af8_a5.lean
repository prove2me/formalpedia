-- Prove2me | solution 1 for WilliamsonShmoys.maximal_planar_supergraph_by_edges__p2m_934089cc_df1f_4da4_b973_c115b2e35af8_a5
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T11:37:54.931774+00:00
-- url     : https://prove2.me/submissions/9959f805-f76e-44c2-b5e0-f711e9480147

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn


open WilliamsonShmoys
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) (hH : HasPlanarDrawingOn H) :
    ∃ K : SimpleGraph V,
      H ≤ K ∧ HasPlanarDrawingOn K ∧
      (letI : Fintype K.edgeSet := Fintype.ofFinite _;
       ∀ L : SimpleGraph V, H ≤ L → HasPlanarDrawingOn L →
         (letI : Fintype L.edgeSet := Fintype.ofFinite _;
          L.edgeFinset.card ≤ K.edgeFinset.card)) := by
  classical
  let graphs : Set (SimpleGraph V) := {L | H ≤ L ∧ HasPlanarDrawingOn L}
  obtain ⟨K, hK, hmax⟩ := graphs.exists_max_image
    (fun L => L.edgeSet.ncard) (Set.toFinite _) ⟨H, le_rfl, hH⟩
  change H ≤ K ∧ HasPlanarDrawingOn K at hK
  refine ⟨K, hK.1, hK.2, ?_⟩
  intro L hL hdraw
  have hle := hmax L ⟨hL, hdraw⟩
  rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset,
    SimpleGraph.coe_edgeFinset, SimpleGraph.coe_edgeFinset]
  exact hle

