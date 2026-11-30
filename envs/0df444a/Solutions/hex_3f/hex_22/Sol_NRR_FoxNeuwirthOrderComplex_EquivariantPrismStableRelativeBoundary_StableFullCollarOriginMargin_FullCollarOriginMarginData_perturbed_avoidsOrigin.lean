-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin.FullCollarOriginMarginData.perturbed_avoidsOrigin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:36:34.811217+00:00
-- url     : https://prove2.me/submissions/4c81352d-40fe-40d9-81bf-e13c4b3ec84f

import Definitions.hex_9c.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyFineMargin
import Definitions.hex_2a.hex_7a.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarOriginMargin
import Theorems.hex_24.hex_f9.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StablePatchedHomotopyFineMargin_avoidsOrigin_of_assignmentClose_half_margin


set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open StablePatchedHomotopyFineMargin
open EquivariantPrismGenericPerturbation
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin.FullCollarOriginMarginData
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin.FullCollarOriginMarginData
theorem _root_.solution
    {hp : Nat.Prime p}
    {F₀ F₁ : ZeroFreeMap hp}
    {H : ZeroFreeHomotopy hp F₀ F₁}
    {A₀ : StableRegularApproximation hp F₀.map}
    {A₁ : StableRegularApproximation hp F₁.map}
    (D : FullCollarOriginMarginData hp H A₀ A₁)
    (perturbed : Assignment hp D.collar.cells)
    (hclose : AssignmentClose perturbed D.assignment (D.margin / 2)) :
    ∀ q : D.collar.cells.Cell,
      AvoidsOrigin (localVertexMap hp D.collar.cells perturbed q) :=
  avoidsOrigin_of_assignmentClose_half_margin hp D.collar.cells
    D.assignment perturbed D.margin_pos D.coordinateNormMargin hclose
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin.FullCollarOriginMarginData
