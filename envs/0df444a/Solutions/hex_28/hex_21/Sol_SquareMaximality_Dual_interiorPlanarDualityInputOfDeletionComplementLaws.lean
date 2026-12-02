-- Prove2me | solution 1 for SquareMaximality.Dual.interiorPlanarDualityInputOfDeletionComplementLaws
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:01:09.093321+00:00
-- url     : https://prove2.me/submissions/e75d0b4a-d692-4c6a-9e7d-9728fe98b829

import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction
import Theorems.hex_7c.hex_99.Thm_SquareMaximality_Dual_interiorPlanarDualityInputOfDeletionComplementLawsAndForestReach
import Theorems.hex_2d.hex_c2.Thm_SquareMaximality_Dual_interiorEventBlock_isEdgeForest
import Theorems.hex_e1.hex_be.Thm_SquareMaximality_Dual_interiorEventBlock_reachable_eq_vacancyDualEdges

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
namespace SquareMaximality.Dual
theorem _root_.solution
    (R S : ℕ) (A : Finset Point)
    (i : Fin (Boundary.canonicalInteriorCount R S A))
    (hRectangle : RectangleTreeComplementLaw (R + 1) (S + 1))
    (hDeletion : VacancyDeletionTreeEquiv R S
      (canonicalInteriorPrimal R S A i)
      (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i)) :
    InteriorPlanarDualityInput A R S i :=
  interiorPlanarDualityInputOfDeletionComplementLawsAndForestReach
    R S A i hRectangle hDeletion
    (interiorEventBlock_isEdgeForest R S A i)
    (interiorEventBlock_reachable_eq_vacancyDualEdges R S A i)
end SquareMaximality.Dual
