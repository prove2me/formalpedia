-- Prove2me | Definitions.hex_3c.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMixedFaceBadSetMeasurable
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RouteBMixedFaceBadSetMeasurable
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:43:46.082092+00:00
-- url     : https://prove2.me/theorems/3cbbcb1e-0e51-5996-951b-73625b5b8705
-- title:
--   Route BMixed Face Bad Set Measurable
-- statement:
--   Definitions and structural lemmas for Route BMixed Face Bad Set Measurable, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBMixedFaceBadSetMeasurable.lean

import Definitions.hex_14.hex_3c.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBCanonicalCoordinateSplit
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Measure.Prod
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
namespace NRR
open FoxNeuwirthOrderComplex
open MeasureTheory
open scoped BigOperators
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace ExplicitAffineRelativeCollar
namespace RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open Polynomials
open RelativeGenericity
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
noncomputable def jointAffineCoordinate
    (base : Assignment hp C) (κ : MixedFaceCase hp C)
    (z : MovableParameterSpace hp C × StandardSimplex p) (j : Fin p) : Real :=
  affineValue
    (localVertexMap hp C
      (assignmentOfMovableParameters hp C base z.1) κ.cell) z.2 j
noncomputable def jointDeviation
    (base : Assignment hp C) (κ : MixedFaceCase hp C)
    (z : MovableParameterSpace hp C × StandardSimplex p)
    (r : Fin (p - 1)) : Real :=
  deviation hp (fun j => jointAffineCoordinate hp C base κ z j) r
noncomputable def jointMean
    (base : Assignment hp C) (κ : MixedFaceCase hp C)
    (z : MovableParameterSpace hp C × StandardSimplex p) : Real :=
  mean hp (fun j => jointAffineCoordinate hp C base κ z j)
def mixedFaceThresholdRelation
    (base : Assignment hp C) (κ : MixedFaceCase hp C)
    (n m : Nat) :
    Set (MovableParameterSpace hp C × StandardSimplex p) :=
  ((({z | z.2 κ.omitted₀ = 0} ∩
      {z | z.2 κ.omitted₁ = 0}) ∩
      {z | 1 / ((n : Real) + 1) ≤ z.2 κ.retained}) ∩
      (⋂ r : Fin (p - 1), {z | jointDeviation hp C base κ z r = 0})) ∩
      {z | 1 / ((m : Real) + 1) ≤ jointMean hp C base κ z}
def mixedFaceThresholdBadSet
    (base : Assignment hp C) (κ : MixedFaceCase hp C)
    (n m : Nat) : Set (MovableParameterSpace hp C) :=
  Prod.fst '' mixedFaceThresholdRelation hp C base κ n m
end RouteB
end ExplicitAffineRelativeCollar
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


