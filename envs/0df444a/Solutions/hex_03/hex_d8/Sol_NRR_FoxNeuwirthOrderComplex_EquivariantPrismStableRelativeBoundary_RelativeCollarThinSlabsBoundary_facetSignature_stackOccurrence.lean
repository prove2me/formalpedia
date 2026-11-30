-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarThinSlabsBoundary.facetSignature_stackOccurrence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:31:08.445867+00:00
-- url     : https://prove2.me/submissions/e31246af-d572-49c6-811f-3e58af68019f

import Definitions.hex_1f.hex_73.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarThinSlabs
import Definitions.hex_32.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismBoundary
import Definitions.hex_bd.hex_23.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarThinSlabsBoundary
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarThinSlabsBoundary
open ExplicitAffineRelativeCollar
open EquivariantPrismGlobalCancellation
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismHorizontalEndpointIdentification
open RelativeCollarMiddlePrism
open RelativeCollarMiddlePrismBoundary
open RelativeCollarMiddlePrismEndpoints
open RelativeCollarThinSlabs
open RefinedAffineMap
open EquivariantPrismVertexParameters
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarThinSlabsBoundary
theorem _root_.solution
    (hp : Nat.Prime p) (N m : Nat) (hm : 0 < m)
    (r : Fin m) (o : (BaseCells hp N).FacetOccurrence) :
    (StackCells hp N m hm).facetSignature
        (stackOccurrence hp N m hm r o) =
      fun i => slabPoint m hm r ((BaseCells hp N).facetSignature o i) := by
  funext i
  rfl
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarThinSlabsBoundary
