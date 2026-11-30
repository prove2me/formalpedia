-- Prove2me | Definitions.hex_c7.hex_ae.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepBoundary
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepBoundary
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:15:53.622073+00:00
-- url     : https://prove2.me/theorems/c7ae8b9a-6075-59f2-80ec-a20204f5c8f1
-- title:
--   Relative Subdivision One Step Boundary
-- statement:
--   Definitions and structural lemmas for Relative Subdivision One Step Boundary, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepBoundary.lean

import Definitions.hex_f2.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepBoundaryBase
import Definitions.hex_bc.hex_e4.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderBoundary
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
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
namespace EquivariantPrismStableRelativeBoundary
namespace RelativeSubdivisionOneStepBoundary
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open ExplicitAffineRelativeCollar
open EquivariantPrismVertexParameters
open RefinedAffineMap
open EquivariantPrismNonhorizontalCancellation
variable {p : Nat}
noncomputable def liftTuple
    (hp : Nat.Prime p) (N : Nat) (q : TopCell hp N)
    (v : Fin (p - 1 + 1) →
      Delta (p - 1) × Set.Icc (0 : Real) 1) :
    Fin p →
      EquivariantPrismVertexParameters.CylinderPoint p :=
  fun i =>
    RelativeSubdivisionOneStepCells.liftPoint hp N q
      (v (Fin.cast
        (Nat.sub_add_cancel hp.pos).symm i))
noncomputable def facetOrbitIndicator
    (hp : Nat.Prime p) (N : Nat)
    (s : (RelativeSubdivisionOneStepCells.cellSystem hp N).Facet)
    (v : Fin p →
      EquivariantPrismVertexParameters.CylinderPoint p) :
    ZMod p := by
  classical
  exact if ∃ o :
      (RelativeSubdivisionOneStepCells.cellSystem hp N).FacetOccurrence,
      (RelativeSubdivisionOneStepCells.cellSystem hp N).facetClass o = s ∧
        ∃ g : PrimeSymmetry hp,
          v =
            fun i =>
              g •
                (RelativeSubdivisionOneStepCells.cellSystem hp N).facetSignature o i
    then 1
    else 0
def fullFacetIndexEquiv
    (hp : Nat.Prime p) :
    Fin (p + 1) ≃ Fin (p - 1 + 2) :=
  finCongr (by
    have := hp.pos
    omega)
noncomputable def localTupleWeight
    (hp : Nat.Prime p) (N : Nat)
    (s : (RelativeSubdivisionOneStepCells.cellSystem hp N).Facet) (q : TopCell hp N)
    (v : Fin (p - 1 + 1) → Delta (p - 1) × Set.Icc (0 : Real) 1) : ZMod p :=
  facetOrbitIndicator hp N s (liftTuple hp N q v)
noncomputable def quotientIndicator
    (s t : (RelativeSubdivisionOneStepCells.cellSystem hp N).Facet) : ZMod p :=
  if t = s then 1 else 0
noncomputable def sideCylinderTuple
    (hp : Nat.Prime p)
    (r : RelativeSubdivisionCylinderCombinatorics.Cell
      (p - 2))
    (tau : Delta (p - 2) → Realization p) :
    Fin p →
      EquivariantPrismVertexParameters.CylinderPoint p :=
  fun i =>
    let i' :
        Fin (p - 2 + 2) :=
      EquivariantPrismNonhorizontalCancellation.orbitFacetIndex hp i
    EquivariantPrismVertexParameters.CylinderPoint.ofProd
      (tau
          (RelativeSubdivisionCylinderCombinatorics.vertex
            (p - 2) r i').1,
        (RelativeSubdivisionCylinderCombinatorics.vertex
          (p - 2) r i').2)
noncomputable def sideMapWeight
    (hp : Nat.Prime p) (N : Nat)
    (s : (RelativeSubdivisionOneStepCells.cellSystem hp N).Facet) (r : RelativeSubdivisionCylinderCombinatorics.Cell (p - 2))
    (tau : Delta (p - 2) → Realization p) : ZMod p :=
  facetOrbitIndicator hp N s (sideCylinderTuple hp r tau)
theorem sideDimension_eq (hp : Nat.Prime p) :
    p - 2 + 1 = p - 1 := by
  have h := hp.two_le
  omega
def sideDomainCast (hp : Nat.Prime p) :
    Delta (p - 2 + 1) → Delta (p - 1) :=
  fun x => (sideDimension_eq hp) ▸ x
def sideRefinementCast (hp : Nat.Prime p)
    (rho : Equiv.Perm (Fin p)) :
    Equiv.Perm (Fin (p - 2 + 2)) :=
  let e : Fin (p - 2 + 2) ≃ Fin p :=
    Equiv.cast (congrArg Fin (by
      have := hp.two_le
      omega))
  e.trans (rho.trans e.symm)
noncomputable def lowerBoundaryCoefficient
    (hp : Nat.Prime p) (N : Nat)
    (s : (RelativeSubdivisionOneStepCells.cellSystem hp N).Facet) : ZMod p :=
  RelativeSubdivisionOneStepBoundaryBase.lowerEndpointPairing hp N (quotientIndicator s)
noncomputable def upperBoundaryCoefficient
    (hp : Nat.Prime p) (N : Nat)
    (s : (RelativeSubdivisionOneStepCells.cellSystem hp N).Facet) : ZMod p :=
  RelativeSubdivisionOneStepBoundaryBase.upperEndpointPairing hp N (quotientIndicator s)
end RelativeSubdivisionOneStepBoundary
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


