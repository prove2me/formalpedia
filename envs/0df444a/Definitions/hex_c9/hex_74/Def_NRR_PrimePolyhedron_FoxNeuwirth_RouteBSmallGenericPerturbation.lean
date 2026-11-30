-- Prove2me | Definitions.hex_c9.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSmallGenericPerturbation
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RouteBSmallGenericPerturbation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:56:37.435808+00:00
-- url     : https://prove2.me/theorems/c9747a32-0a7f-58a8-9493-caba20392da4
-- title:
--   Route BSmall Generic Perturbation
-- statement:
--   Definitions and structural lemmas for Route BSmall Generic Perturbation, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBSmallGenericPerturbation.lean

import Definitions.hex_93.hex_e2.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFullBadSetNullity
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
namespace NRR
open FoxNeuwirthOrderComplex
open MeasureTheory
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace ExplicitAffineRelativeCollar
namespace RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open RelativeGenericity
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open EquivariantPrismGenericPerturbation
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
noncomputable def perturbationControlRadius (eps margin : Real) : Real :=
  min eps (margin / 2)
def AllCellsFacetRegular
    (base : Assignment hp C) (x : MovableParameterSpace hp C) : Prop :=
  ∀ q : C.Cell,
    FacetRegular hp
      (localVertexMap hp C (assignmentOfMovableParameters hp C base x) q)
def FrozenPositiveSupportRaySafe
    (a : Assignment hp C) : Prop :=
  ∀ (q : C.Cell) (w : StandardSimplex p)
      (i j : Fin (p + 1)), i ≠ j →
    (∀ r : Fin (p - 1),
      deviation hp (affineValue (localVertexMap hp C a q) w) r = 0) →
    0 < mean hp (affineValue (localVertexMap hp C a q) w) →
    (∀ k : Fin (p + 1), 0 < w k →
      ∀ c : Fin p, IsFrozenParameter hp C (localParameter hp C q k c)) →
    ¬ (w i = 0 ∧ w j = 0)
structure SafePerturbationBall
    (base : Assignment hp C) (eps margin : Real) where
  center : MovableParameterSpace hp C
  radius : Real
  radius_pos : 0 < radius
  closeToBase : ∀ x ∈ Metric.ball center radius,
    AssignmentClose
      (assignmentOfMovableParameters hp C base x) base
      (perturbationControlRadius eps margin)
  facetRegular : ∀ x ∈ Metric.ball center radius,
    AllCellsFacetRegular hp C base x
def AllRestrictedFacetPolynomialsNonzero
    (base : Assignment hp C) : Prop :=
  ∀ (q : C.Cell) (k : Fin (p + 1)),
    restrictedFacetDeterminantPolynomial hp C base q k ≠ 0
def AllFacetRegularityWitnesses
    (base : Assignment hp C) : Prop :=
  ∀ (q : C.Cell) (k : Fin (p + 1)),
    ∃ x : MovableParameterSpace hp C,
      facetDeterminant hp
        (localVertexMap hp C (assignmentOfMovableParameters hp C base x) q) k ≠ 0
structure SmallGenericPerturbationResult
    (base : Assignment hp C) (eps margin : Real) where
  move : MovableParameterSpace hp C
  closeToBase : AssignmentClose
    (assignmentOfMovableParameters hp C base move) base eps
  fixesFrozen : ∀ {s : Parameter hp C}, IsFrozenParameter hp C s →
    assignmentOfMovableParameters hp C base move s = base s
  equivariant : ∀ (g : PrimeSymmetry hp) (v : GlobalVertex hp C),
    vectorValue hp C (assignmentOfMovableParameters hp C base move) (g • v) =
      g • vectorValue hp C (assignmentOfMovableParameters hp C base move) v
  retainedMargin : LocalAffineCoordinateNormMargin hp C
    (assignmentOfMovableParameters hp C base move) (margin / 2)
  facetRegular : ∀ q : C.Cell,
    FacetRegular hp
      (localVertexMap hp C
        (assignmentOfMovableParameters hp C base move) q)
  avoidsPositiveRayCodimTwo : ∀ q : C.Cell,
    AvoidsPositiveRayCodimTwo hp
      (localVertexMap hp C
        (assignmentOfMovableParameters hp C base move) q)
  avoidsOrigin : ∀ q : C.Cell,
    AvoidsOrigin
      (localVertexMap hp C
        (assignmentOfMovableParameters hp C base move) q)
  positiveRayGeneralPosition : ∀ q : C.Cell,
    PositiveRayGeneralPosition hp
      (localVertexMap hp C
        (assignmentOfMovableParameters hp C base move) q)
end RouteB
end ExplicitAffineRelativeCollar
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


