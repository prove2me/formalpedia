-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRelativeMesh.fineFullCollarConstruction_of_referenceControl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:11:07.615834+00:00
-- url     : https://prove2.me/submissions/f14ffd85-2f99-46fb-9765-984da6c39e6f

import Definitions.hex_2a.hex_7a.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarOriginMargin
import Definitions.hex_f5.hex_a4.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRelativeMesh

set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRelativeMesh
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open AffinePositiveRayBoundary
open StablePatchedHomotopyBoundary
open StablePatchedHomotopyFineMargin
open StableFullCollarOriginMargin
open EquivariantPrismSubdivisionMargin
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRelativeMesh
theorem _root_.solution
    (HR : FineFullCollarReferenceControlConstructionTheorem) :
    FineFullCollarConstructionTheorem := by
  intro p hp F₀ F₁ H A₀ A₁
  exact ⟨(Classical.choice (HR hp F₀ F₁ H A₀ A₁)).toFineFullCollarData⟩
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRelativeMesh
