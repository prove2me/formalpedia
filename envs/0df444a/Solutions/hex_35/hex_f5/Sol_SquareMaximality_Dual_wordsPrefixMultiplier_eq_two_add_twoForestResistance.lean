-- Prove2me | solution 1 for SquareMaximality.Dual.wordsPrefixMultiplier_eq_two_add_twoForestResistance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:25:18.905038+00:00
-- url     : https://prove2.me/submissions/16d3b235-846d-4fbc-a4aa-8868867e8826

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Theorems.hex_d0.hex_f1.Thm_SquareMaximality_Dual_seriesExtension_multiplier_eq_two_add_resistance
import Theorems.hex_03.hex_62.Thm_SquareMaximality_Dual_wordsPrefixGraph_succ_eq_seriesExtension
import Theorems.hex_77.hex_65.Thm_SquareMaximality_Dual_wordsPrefixGraph_current_isIsolated
import Theorems.hex_25.hex_65.Thm_SquareMaximality_Dual_wordsPrefixGraph_square_neighbors_reachable
import Theorems.hex_e2.hex_e8.Thm_SquareMaximality_Dual_square_step_vertices_pairwise_ne

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint) (k : ℕ)
    (hk : k < Fintype.card V) (z : Boundary.LatticePoint)
    (hLattice : G ≤ Boundary.faceLattice.comap coord)
    (hsquare : ContainsUnitSquare G coord z)
    (hcoord : coord ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) =
      (z.1 + 1, z.2)) :
    wordsPrefixMultiplier G coord k =
      2 + twoForestResistance (wordsPrefixGraph G coord k)
        (unitSquareSWVertex hsquare) (unitSquareNECornerVertex hsquare) := by
  rcases square_step_vertices_pairwise_ne coord k hk z hsquare hcoord with
    ⟨hvsw, hvne, hswne⟩
  rw [wordsPrefixMultiplier,
    wordsPrefixGraph_succ_eq_seriesExtension G coord k hk z hLattice hsquare hcoord]
  exact seriesExtension_multiplier_eq_two_add_resistance
    hvsw hvne hswne (wordsPrefixGraph_current_isIsolated G coord k hk)
    (wordsPrefixGraph_square_neighbors_reachable coord k hk z hsquare hcoord)
end SquareMaximality.Dual
