-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionEndpointCollar.relativeAffineCollarExists
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:06:57.331641+00:00
-- url     : https://prove2.me/submissions/0edd1875-e753-42b0-a3bb-88f9e048d45a

import Definitions.hex_31.hex_c1.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarCompose
import Definitions.hex_91.hex_63.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarThinSlabsEndpoints
import Definitions.hex_03.hex_a9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionEndpointCollar

set_option autoImplicit true
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionEndpointCollar
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarReverse
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionEndpointCollar
theorem _root_.solution
    (hp : Nat.Prime p) (N₀ N₁ : Nat) :
    ∃ (M L : Nat), RelativeAffineCollarExists hp N₀ N₁ M L :=
  ⟨(endpointWitness hp N₀ N₁).commonLevel,
    (endpointWitness hp N₀ N₁).timeLevel,
    ⟨(endpointWitness hp N₀ N₁).collar⟩⟩
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionEndpointCollar
