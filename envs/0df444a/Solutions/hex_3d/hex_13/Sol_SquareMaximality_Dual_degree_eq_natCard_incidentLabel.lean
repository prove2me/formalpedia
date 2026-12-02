-- Prove2me | solution 1 for SquareMaximality.Dual.degree_eq_natCard_incidentLabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:46:10.948084+00:00
-- url     : https://prove2.me/submissions/e3fe1705-f9ea-4908-957f-0a19e7c039ee

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Theorems.hex_7e.hex_1d.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMultiplicity_of_ne
import Theorems.hex_48.hex_04.Thm_SquareMaximality_Multigraph_LabeledMultigraph_isLoop_iff_exists_isLoopAt


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
namespace SquareMaximality.Dual
theorem _root_.solution {V E : Type*}
    [Fintype V] [Finite E] (G : LabeledMultigraph V E)
    (hloop : ∀ e, ¬G.IsLoop e) (u : V) :
    G.degree u = Nat.card (IncidentLabel G u) := by
  classical
  calc
    G.degree u = ∑ v, G.edgeMultiplicity u v := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases huv : u = v
      · subst v
        rw [G.adjacencyMultiplicity_self]
        apply Eq.symm
        apply Finite.card_eq_zero_iff.mpr
        constructor
        intro e
        exact hloop e.1 ((G.isLoop_iff_exists_isLoopAt e.1).2 ⟨u, e.2⟩)
      · exact G.adjacencyMultiplicity_of_ne huv
    _ = ∑ v, Nat.card (G.LinkEdge u v) := rfl
    _ = Nat.card (Σ v, G.LinkEdge u v) := Nat.card_sigma.symm
    _ = Nat.card (IncidentLabel G u) :=
      Nat.card_congr (sigmaLinkEdgeEquivIncidentLabel G u)
end SquareMaximality.Dual
