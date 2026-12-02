-- Prove2me | solution 1 for SquareMaximality.Dual.interiorDeletionConnected_of_hull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:37:05.785957+00:00
-- url     : https://prove2.me/submissions/08e34951-3ee9-4fd9-b554-9b93cf10e875

import Definitions.hex_de.hex_ff.Def_SquareMaximality_Dual_InteriorFactor
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_a5.hex_b5.Def_SquareMaximality_Boundary_Cellulation
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Theorems.hex_57.hex_ae.Thm_SquareMaximality_Dual_interiorDeletionNaturalGraph_connected

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    {R S : ℕ} {A : Finset Point}
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected)
    (i : Fin (Boundary.canonicalInteriorCount R S A)) :
    InteriorDeletionConnected A R S i := by
  exact (interiorDeletionNaturalGraphIso R S A i).connected_iff.mp
    (interiorDeletionNaturalGraph_connected hHull hconn i)
end SquareMaximality.Dual
