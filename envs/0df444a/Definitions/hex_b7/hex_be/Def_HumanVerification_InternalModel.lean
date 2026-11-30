-- Prove2me | Definitions.hex_b7.hex_be.Def_HumanVerification_InternalModel
-- name    : HumanVerification_InternalModel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:10:38.142218+00:00
-- url     : https://prove2.me/theorems/b7be5212-0c35-57af-9f1c-e884376f1a89
-- title:
--   Internal Model
-- statement:
--   Definitions and structural lemmas for Internal Model, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/InternalModel.lean

import Mathlib
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact

set_option autoImplicit true
open Set MeasureTheory
noncomputable section
namespace NRR.HumanExport
abbrev Plane := EuclideanSpace ℝ (Fin 2)
class ConvexFigureModel (α : Type) where
  carrier : α → Set Plane
  isConvex : ∀ F, Convex ℝ (carrier F)
  isCompact : ∀ F, IsCompact (carrier F)
  hasNonemptyInterior : ∀ F, (interior (carrier F)).Nonempty
  ofBody : NRR.Geometry.ConvexBody Plane → α
  carrier_ofBody : ∀ K, carrier (ofBody K) = (K : Set Plane)
namespace ConvexFigureModel
variable {α : Type} [ConvexFigureModel α]
def toBody (F : α) : NRR.Geometry.ConvexBody Plane where
  carrier := ConvexFigureModel.carrier F
  convex' := ConvexFigureModel.isConvex F
  isCompact' := ConvexFigureModel.isCompact F
  interior_nonempty' := ConvexFigureModel.hasNonemptyInterior F
end ConvexFigureModel
abbrev area {α : Type} [ConvexFigureModel α] (F : α) : ENNReal :=
  volume (ConvexFigureModel.carrier F)
abbrev perimeter {α : Type} [ConvexFigureModel α] (F : α) : ENNReal :=
  (μH[1] : Measure Plane) (frontier (ConvexFigureModel.carrier F))
abbrev IsConvexPartition {α : Type} [ConvexFigureModel α] {n : ℕ}
    (F : α) (pieces : Fin n → α) : Prop :=
  ConvexFigureModel.carrier F =
      ⋃ i, ConvexFigureModel.carrier (pieces i) ∧
  ∀ i j, i ≠ j →
    Disjoint
      (interior (ConvexFigureModel.carrier (pieces i)))
      (interior (ConvexFigureModel.carrier (pieces j)))
end NRR.HumanExport


