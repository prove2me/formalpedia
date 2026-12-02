-- Prove2me | solution 1 for SquareMaximality.Dual.interiorEventBlock_isEdgeForest
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:00:00.758611+00:00
-- url     : https://prove2.me/submissions/9d6bf546-ebd7-4b2c-884b-16817a7d14b7

import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction
import Theorems.hex_53.hex_8d.Thm_SquareMaximality_Multigraph_LabeledMultigraph_isEdgeForest_of_simpleGraphOn_isAcyclic
import Theorems.hex_74.hex_0c.Thm_SquareMaximality_Dual_simpleGraphOn_ambientBlockOfFaceStarTree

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
    (j : Fin (interiorFaceStarTreeCount R S A i)) :
    (rectangleDual (R + 1) (S + 1)).IsEdgeForest
      (interiorEventBlock R S A i j) := by
  let G := rectangleDual (R + 1) (S + 1)
  let T := interiorFaceStarTreeAt R S A i j
  let emb := boundedDualCoreToDualVertex
    (canonicalInteriorPrimal R S A i)
  have hGconn : G.Connected := rectangleDual_connected_pos (by omega) (by omega)
  apply G.isEdgeForest_of_simpleGraphOn_isAcyclic hGconn
  · intro e he hloop
    obtain ⟨p, rfl⟩ := (mem_ambientBlockOfFaceStarTree T e).mp he
    apply T.1.not_isDiag_of_mem_edgeSet p.2
    apply (Sym2.isDiag_map emb.injective).mp
    rw [← ambientLabelOfFaceStarEdge_ends T p]
    exact hloop
  · intro e he d hd heq
    obtain ⟨p, rfl⟩ := (mem_ambientBlockOfFaceStarTree T e).mp he
    obtain ⟨q, rfl⟩ := (mem_ambientBlockOfFaceStarTree T d).mp hd
    apply congrArg (ambientLabelOfFaceStarEdge T)
    apply Subtype.ext
    apply Sym2.map.injective emb.injective
    rw [← ambientLabelOfFaceStarEdge_ends T p,
      ← ambientLabelOfFaceStarEdge_ends T q]
    exact heq
  · change ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
        (ambientBlockOfFaceStarTree T :
          Set (RectangleEdge (R + 1) (S + 1)))).IsAcyclic
    rw [simpleGraphOn_ambientBlockOfFaceStarTree T]
    exact SimpleGraph.IsAcyclic.map_embedding T.2.2.isAcyclic emb
end SquareMaximality.Dual
