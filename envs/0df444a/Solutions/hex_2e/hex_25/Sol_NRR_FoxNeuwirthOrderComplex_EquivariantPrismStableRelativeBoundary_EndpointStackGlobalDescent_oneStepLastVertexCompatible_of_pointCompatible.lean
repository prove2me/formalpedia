-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent.oneStepLastVertexCompatible_of_pointCompatible
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:09:22.762229+00:00
-- url     : https://prove2.me/submissions/422e5cf0-0389-47a6-9e50-9bc6440683c1

import Definitions.hex_eb.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackLastVertexCore
import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
import Definitions.hex_56.hex_8d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackGlobalDescent
import Theorems.hex_7c.hex_4f.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackGlobalDescent_decoratedSelectedVector_eq_map

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent
noncomputable section
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent
theorem _root_.solution
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F)
    (hpoint : OneStepLastVertexPointCompatible hp A) :
    OneStepLastVertexCompatible hp A := by
  intro a b hab
  rw [decoratedSelectedVector_eq_map, decoratedSelectedVector_eq_map]
  exact congrArg A.map (hpoint a b hab)
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent
