-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepCollar.relativeAffineCollarExists_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:06:40.111746+00:00
-- url     : https://prove2.me/submissions/ac6fc4e4-9a99-44a7-ad4f-745df0e087a3

import Definitions.hex_c7.hex_ae.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepBoundary
import Definitions.hex_9a.hex_cc.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepCollar

set_option autoImplicit true
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepCollar
open scoped BigOperators
open ExplicitAffineRelativeCollar
open RefinedAffineMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepCollar
theorem _root_.solution
    (hp : Nat.Prime p) (N : Nat) :
    RelativeAffineCollarExists hp N (N + 1) (N + 1) 0 :=
  ⟨endpointIdentifiedCollar hp N⟩
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepCollar
