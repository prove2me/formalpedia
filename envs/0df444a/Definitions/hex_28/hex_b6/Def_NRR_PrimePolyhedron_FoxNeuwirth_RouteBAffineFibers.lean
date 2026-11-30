-- Prove2me | Definitions.hex_28.hex_b6.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBAffineFibers
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RouteBAffineFibers
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:48:57.404817+00:00
-- url     : https://prove2.me/theorems/28b63a1c-acfa-5202-ae1e-1701ef4ebe27
-- title:
--   Route BAffine Fibers
-- statement:
--   Definitions and structural lemmas for Route BAffine Fibers, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBAffineFibers.lean

import Definitions.hex_1d.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMixedFaceIncidence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace NRR
open FoxNeuwirthOrderComplex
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
noncomputable def MixedFaceCase.selectedParameter
    (κ : MixedFaceCase hp C) : MovableParameter hp C :=
  ⟨localParameter hp C κ.cell κ.retained κ.coordinate, κ.movable⟩
noncomputable def selectedOrbitIndicator
    (κ : MixedFaceCase hp C) (i : Fin (p + 1)) (j : Fin p) : Real :=
  if localParameter hp C κ.cell i j = κ.selectedParameter hp C then 1 else 0
noncomputable def deviationOrbitCoefficient
    (κ : MixedFaceCase hp C) (w : StandardSimplex p)
    (r : Fin (p - 1)) : Real :=
  ∑ i : Fin (p + 1), w i *
    (selectedOrbitIndicator hp C κ i
        (ReferenceAffineOrbitCount.coordinateLabel hp r) -
      selectedOrbitIndicator hp C κ i
        (ReferenceAffineOrbitCount.lastLabel hp))
noncomputable def deviationFiberIntercept
    (base : Assignment hp C) (x : MovableParameterSpace hp C)
    (κ : MixedFaceCase hp C) (w : StandardSimplex p)
    (r : Fin (p - 1)) : Real :=
  deviation hp
    (affineValue
      (localVertexMap hp C
        (assignmentOfMovableParameters hp C base
          (replaceCoordinate hp C x (κ.selectedParameter hp C) 0)) κ.cell) w) r
def mixedFaceScalarFiber
    (base : Assignment hp C) (x : MovableParameterSpace hp C)
    (κ : MixedFaceCase hp C) (w : StandardSimplex p) : Set Real :=
  {t | (∀ r : Fin (p - 1),
      deviation hp
        (affineValue
          (localVertexMap hp C
            (assignmentOfMovableParameters hp C base
              (replaceCoordinate hp C x (κ.selectedParameter hp C) t)) κ.cell) w) r = 0) ∧
    0 < mean hp
      (affineValue
        (localVertexMap hp C
          (assignmentOfMovableParameters hp C base
            (replaceCoordinate hp C x (κ.selectedParameter hp C) t)) κ.cell) w)}
end RouteB
end ExplicitAffineRelativeCollar
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


