-- Prove2me | Definitions.hex_bc.hex_e4.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderBoundary
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderBoundary
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:41:25.717133+00:00
-- url     : https://prove2.me/theorems/bce4c6a8-491c-5649-bf64-30e24d289890
-- title:
--   Relative Subdivision Cylinder Boundary
-- statement:
--   Definitions and structural lemmas for Relative Subdivision Cylinder Boundary, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean

import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics
import Definitions.hex_14.hex_9c.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteSimplexDoubleBoundary
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace NRR
namespace FoxNeuwirthOrderComplex
namespace RelativeSubdivisionCylinderBoundary
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary
def deleteTuple
    {X : Type} {n : Nat} (v : Fin (n + 2) → X) (j : Fin (n + 2)) :
    Fin (n + 1) → X :=
  fun i => v (j.succAbove i)
def coneTuple
    {X : Type} {n : Nat} (a : X) (v : Fin n → X) :
    Fin (n + 1) → X :=
  Fin.cases a v
noncomputable def facetTuple
    (d : Nat) (q : RelativeSubdivisionCylinderCombinatorics.Cell d) (j : Fin (d + 2)) :
    Fin (d + 1) → Delta d × Set.Icc (0 : Real) 1 :=
  deleteTuple (RelativeSubdivisionCylinderCombinatorics.vertex d q) j
noncomputable def fullBoundaryPairing
    (R : Type) [CommRing R] (d : Nat)
    (W : (Fin (d + 1) → Delta d × Set.Icc (0 : Real) 1) → R) : R :=
  ∑ q : RelativeSubdivisionCylinderCombinatorics.Cell d,
    RelativeSubdivisionCylinderCombinatorics.Oriented.coefficient R d q *
      ∑ j : Fin (d + 2),
        SimplicialChain.faceSign j * W (facetTuple d q j)
noncomputable def basePairing
    (R : Type) [CommRing R] (d : Nat)
    (W : (Fin (d + 1) → Delta d × Set.Icc (0 : Real) 1) → R) : R :=
  ∑ q : RelativeSubdivisionCylinderCombinatorics.Cell d, RelativeSubdivisionCylinderCombinatorics.Oriented.coefficient R d q * W (RelativeSubdivisionCylinderCombinatorics.Oriented.baseFacetVertex d q)
def tupleBoundaryWeight
    {R X : Type} [CommRing R] (d : Nat)
    (W : (Fin d → X) → R) (v : Fin (d + 1) → X) : R :=
  ∑ j : Fin (d + 1), ((-1 : R) ^ j.1) *
    W (fun i : Fin d => v (j.succAbove i))
def BaseChainClosed (R : Type) [CommRing R] (d : Nat) : Prop :=
  match d with
  | 0 => True
  | n + 1 => ∀ W :
      (Fin (n + 1) → Delta (n + 1) × Set.Icc (0 : Real) 1) → R,
      RelativeSubdivisionCylinderCombinatorics.Oriented.baseFacetPairing R (n + 1) (tupleBoundaryWeight (n + 1) W) = 0
noncomputable def sideTuple
    (d : Nat) (k : Fin (d + 2))
    (v : Fin (d + 1) → Delta d × Set.Icc (0 : Real) 1) :
    Fin (d + 1) → Delta (d + 1) × Set.Icc (0 : Real) 1 :=
  fun i => RelativeSubdivisionCylinderCombinatorics.sidePoint d k (v i)
end RelativeSubdivisionCylinderBoundary
end FoxNeuwirthOrderComplex
end NRR


