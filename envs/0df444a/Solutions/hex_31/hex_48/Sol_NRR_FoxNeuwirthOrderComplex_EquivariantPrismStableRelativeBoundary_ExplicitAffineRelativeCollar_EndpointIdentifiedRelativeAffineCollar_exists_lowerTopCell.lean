-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.EndpointIdentifiedRelativeAffineCollar.exists_lowerTopCell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:35:11.915151+00:00
-- url     : https://prove2.me/submissions/3cfeca67-81e5-4e28-90a7-9dda9cfd0320

import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators
open Geometry
open FoxNeuwirthOrderComplex
open MvPolynomial
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open AffinePositiveRayBoundary
variable {p : Nat}
attribute [instance]
  RelativeAffineCellSystem.instCellFintype
  RelativeAffineCellSystem.instCellDecidableEq
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.EndpointIdentifiedRelativeAffineCollar
variable {N₀ N₁ M L : Nat}
variable (C : EndpointIdentifiedRelativeAffineCollar hp N₀ N₁ M L)
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.EndpointIdentifiedRelativeAffineCollar
theorem _root_.solution
    (s : C.cells.Facet) (hs : C.cells.IsLowerFacet s) :
    ∃ q : RefinedAffineMap.TopCell hp N₀, C.lowerFacet q = s :=
  C.lowerFacet_exhaustive s hs
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.EndpointIdentifiedRelativeAffineCollar
