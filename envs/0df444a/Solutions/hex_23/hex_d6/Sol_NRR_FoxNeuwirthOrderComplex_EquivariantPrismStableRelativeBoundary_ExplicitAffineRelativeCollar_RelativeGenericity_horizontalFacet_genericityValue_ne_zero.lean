-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity.horizontalFacet_genericityValue_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:07:21.657503+00:00
-- url     : https://prove2.me/submissions/5333c498-0fcc-41d6-bdff-835392b0985a

import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
import Theorems.hex_1b.hex_27.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_HorizontalVertexFixed_toEndpointBoundaryFixed
import Theorems.hex_21.hex_07.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_facetDeterminant_ne_zero_of_eq_refined_primeSmul


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open FoxNeuwirthOrderComplex
open MvPolynomial
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open Polynomials
open EquivariantPrismGenericPerturbation
variable {p : Nat}
variable {N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity
theorem _root_.solution
    {F₀ F₁ : RefinedAffineMap.ContinuousCoordinateMap p}
    (A₀ : RefinedAffineMap.StableRegularApproximation hp F₀)
    (A₁ : RefinedAffineMap.StableRegularApproximation hp F₁)
    {M L : Nat}
    (D : EndpointIdentifiedRelativeAffineCollar hp
      A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L)
    (a : Assignment hp D.cells)
    (B : HorizontalVertexFixed hp A₀ A₁ D a)
    (q : D.cells.Cell) (k : Fin (p + 1))
    (hhorizontal : D.cells.IsHorizontalFacet (D.cells.facetClass (q, k))) :
    genericityValue hp D.cells a (Sum.inl (q, k)) ≠ 0 := by
  change facetDeterminant hp (localVertexMap hp D.cells a q) k ≠ 0
  let E : EndpointBoundaryFixed hp A₀ A₁ D a :=
    B.toEndpointBoundaryFixed hp A₀ A₁ D a
  rcases hhorizontal with hlower | hupper
  · obtain ⟨q₀, hq₀⟩ :=
      D.lowerFacet_exhaustive (D.cells.facetClass (q, k)) hlower
    rcases E.lowerData q₀ (q, k) hq₀.symm with ⟨g, hvertex, haffine⟩
    exact facetDeterminant_ne_zero_of_eq_refined_primeSmul hp
      (localVertexMap hp D.cells a q) k A₀.toRegularApproximation.level
      A₀.toRegularApproximation.map q₀ g hvertex
      (A₀.toRegularApproximation.regular q₀)
  · obtain ⟨q₁, hq₁⟩ :=
      D.upperFacet_exhaustive (D.cells.facetClass (q, k)) hupper
    rcases E.upperData q₁ (q, k) hq₁.symm with ⟨g, hvertex, haffine⟩
    exact facetDeterminant_ne_zero_of_eq_refined_primeSmul hp
      (localVertexMap hp D.cells a q) k A₁.toRegularApproximation.level
      A₁.toRegularApproximation.map q₁ g hvertex
      (A₁.toRegularApproximation.regular q₁)
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity
