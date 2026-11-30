-- Prove2me | Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:38:29.979396+00:00
-- url     : https://prove2.me/theorems/0861c863-6de3-59bc-b07d-f1c186c7ca45
-- title:
--   Explicit Affine Relative Collar Genericity
-- statement:
--   Definitions and structural lemmas for Explicit Affine Relative Collar Genericity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarGenericity.lean

import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace NRR
open scoped BigOperators
open FoxNeuwirthOrderComplex
open MvPolynomial
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace ExplicitAffineRelativeCollar
namespace RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open Polynomials
open EquivariantPrismGenericPerturbation
variable {p : Nat}
variable {N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
def IsRelativeGeneric
    (base : Assignment hp C) (move : MovableParameter hp C → Real) : Prop :=
  ∀ i : RelativeGenericityIndex hp C,
    MvPolynomial.eval move (restrictedGenericityPolynomial hp C base i) ≠ 0
def RequiresMovableGenericityWitness
    (i : RelativeGenericityIndex hp C) : Prop :=
  match i with
  | Sum.inl qk => ¬ C.IsHorizontalFacet (C.facetClass qk)
  | Sum.inr _ => True
noncomputable def movableRestriction
    (base : Assignment hp C) : MovableParameter hp C → Real :=
  fun q => base q.1
def HorizontalPositiveRayCodimTwoSafe
    (a : Assignment hp C) : Prop :=
  ∀ (q : C.Cell) (w : StandardSimplex p) (i j : Fin (p + 1)), (hij : i ≠ j) →
    (∀ r : Fin (p - 1),
      deviation hp (affineValue (localVertexMap hp C a q) w) r = 0) →
    0 < mean hp (affineValue (localVertexMap hp C a q) w) →
    IsPurelyHorizontalCodimTwo hp C q (i, omittedIndex i j hij) →
    ¬ (w i = 0 ∧ w j = 0)
def HorizontalEndpointSkeletonRepresentation
    {F₀ F₁ : RefinedAffineMap.ContinuousCoordinateMap p}
    (A₀ : RefinedAffineMap.StableRegularApproximation hp F₀)
    (A₁ : RefinedAffineMap.StableRegularApproximation hp F₁)
    {M L : Nat}
    (D : EndpointIdentifiedRelativeAffineCollar hp
      A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L)
    (a : Assignment hp D.cells) : Prop :=
  ∀ (q : D.cells.Cell) (w : StandardSimplex p) (i j : Fin (p + 1)), (hij : i ≠ j) →
    IsPurelyHorizontalCodimTwo hp D.cells q (i, omittedIndex i j hij) →
    w i = 0 ∧ w j = 0 →
      (∃ (q₀ : RefinedAffineMap.TopCell hp A₀.toRegularApproximation.level)
          (u : StandardSimplex (p - 1)),
        ¬ StandardSimplex.IsInterior u ∧
        affineValue (localVertexMap hp D.cells a q) w =
          RefinedAffineMap.value hp A₀.toRegularApproximation.level
            A₀.toRegularApproximation.map q₀ u) ∨
      (∃ (q₁ : RefinedAffineMap.TopCell hp A₁.toRegularApproximation.level)
          (u : StandardSimplex (p - 1)),
        ¬ StandardSimplex.IsInterior u ∧
        affineValue (localVertexMap hp D.cells a q) w =
          RefinedAffineMap.value hp A₁.toRegularApproximation.level
            A₁.toRegularApproximation.map q₁ u)
noncomputable def localParameter
    (q : C.Cell) (i : Fin (p + 1)) (j : Fin p) : Parameter hp C :=
  Quotient.mk _ (sampleVertex hp C (q, i), j)
def LocalAffineCoordinateNormMargin
    (a : Assignment hp C) (m : Real) : Prop :=
  ∀ (q : C.Cell) (w : StandardSimplex p),
    ∃ j : Fin p,
      m ≤ |affineValue (localVertexMap hp C a q) w j|
structure PerturbationResult
    (base : Assignment hp C) (m : Real) where
  move : MovableParameter hp C → Real
  closeToBase : AssignmentClose
    (replaceMovable hp C base move) base (m / 2)
  relativeGeneric : IsRelativeGeneric hp C base move
  retainedMargin : LocalAffineCoordinateNormMargin hp C
    (replaceMovable hp C base move) (m / 2)
  avoidsOrigin : ∀ q : C.Cell,
    AvoidsOrigin (localVertexMap hp C (replaceMovable hp C base move) q)
end RelativeGenericity
end ExplicitAffineRelativeCollar
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


