-- Prove2me | Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:37:52.582224+00:00
-- url     : https://prove2.me/theorems/d756af60-5e37-5fee-ac61-9c84e4fcac85
-- title:
--   Explicit Affine Relative Collar Stokes
-- statement:
--   Definitions and structural lemmas for Explicit Affine Relative Collar Stokes, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean

import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_c7.hex_8e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RegularApproximationStability
import Mathlib.LinearAlgebra.Matrix.Reindex
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace NRR
open scoped BigOperators
open FoxNeuwirthOrderComplex
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace ExplicitAffineRelativeCollar
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismGlobalCancellation
open Parameters
open Polynomials
variable {p : Nat}
variable {N₀ N₁ M L : Nat}
namespace FoxNeuwirthRelativeAffineCollar
variable (hp : Nat.Prime p)
variable (C : FoxNeuwirthRelativeAffineCollar hp N₀ N₁ M L)
noncomputable def occurrenceUnsignedFacetIndex
    (a : Assignment hp C.cells) (o : C.cells.FacetOccurrence) : ZMod p :=
  unsignedFacetIndex hp (localVertexMap hp C.cells a o.1) o.2
noncomputable def facetWeight
    (a : Assignment hp C.cells) (s : C.cells.Facet) : ZMod p := by
  classical
  by_cases h : ∃ o : C.cells.FacetOccurrence, C.cells.facetClass o = s
  · exact C.occurrenceUnsignedFacetIndex hp a (Classical.choose h)
  · exact 0
noncomputable def globalSignedFacetSum
    (a : Assignment hp C.cells) : ZMod p :=
  ∑ o : C.cells.FacetOccurrence,
    C.cells.coefficient o.1 * RelativeAffineCellSystem.alternatingSign o.2 *
      C.facetWeight hp a (C.cells.facetClass o)
def LocalPositiveRayStokes (a : Assignment hp C.cells) : Prop :=
  ∀ q : C.cells.Cell,
    ∑ k : Fin (p + 1), facetIndex hp (localVertexMap hp C.cells a q) k = 0
noncomputable def lowerHorizontalContribution
    (a : Assignment hp C.cells) : ZMod p :=
  ∑ s : C.cells.Facet,
    C.lowerBoundaryCoefficient s * C.facetWeight hp a s
noncomputable def upperHorizontalContribution
    (a : Assignment hp C.cells) : ZMod p :=
  ∑ s : C.cells.Facet,
    C.upperBoundaryCoefficient s * C.facetWeight hp a s
end FoxNeuwirthRelativeAffineCollar
def refinedVertexEquiv (hp : Nat.Prime p) :
    Fin p ≃ Fin (p - 1 + 1) :=
  augmentedRowEquiv hp
def refinedVertexIndex (hp : Nat.Prime p) (i : Fin p) :
    Fin (p - 1 + 1) :=
  refinedVertexEquiv hp i
structure EndpointBoundaryFixed
    {F₀ F₁ : RefinedAffineMap.ContinuousCoordinateMap p}
    (hp : Nat.Prime p)
    (A₀ : RefinedAffineMap.StableRegularApproximation hp F₀)
    (A₁ : RefinedAffineMap.StableRegularApproximation hp F₁)
    {M L : Nat}
    (C : EndpointIdentifiedRelativeAffineCollar hp
      A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L)
    (a : Assignment hp C.cells) : Prop where
  lowerData : ∀ (q : RefinedAffineMap.TopCell hp A₀.toRegularApproximation.level)
    (o : C.cells.FacetOccurrence),
    C.cells.facetClass o = C.lowerFacet q →
      ∃ g : PrimeSymmetry hp,
        (∀ i : Fin p,
          facetValue (localVertexMap hp C.cells a o.1) o.2 i =
            g • RefinedAffineMap.vertexValue hp A₀.toRegularApproximation.level
              A₀.toRegularApproximation.map q (refinedVertexIndex hp i)) ∧
        (∀ w : StandardSimplex (p - 1),
          facetAffineValue (localVertexMap hp C.cells a o.1) o.2 w =
            g • RefinedAffineMap.value hp A₀.toRegularApproximation.level
              A₀.toRegularApproximation.map q w)
  upperData : ∀ (q : RefinedAffineMap.TopCell hp A₁.toRegularApproximation.level)
    (o : C.cells.FacetOccurrence),
    C.cells.facetClass o = C.upperFacet q →
      ∃ g : PrimeSymmetry hp,
        (∀ i : Fin p,
          facetValue (localVertexMap hp C.cells a o.1) o.2 i =
            g • RefinedAffineMap.vertexValue hp A₁.toRegularApproximation.level
              A₁.toRegularApproximation.map q (refinedVertexIndex hp i)) ∧
        (∀ w : StandardSimplex (p - 1),
          facetAffineValue (localVertexMap hp C.cells a o.1) o.2 w =
            g • RefinedAffineMap.value hp A₁.toRegularApproximation.level
              A₁.toRegularApproximation.map q w)
structure HorizontalVertexFixed
    {F₀ F₁ : RefinedAffineMap.ContinuousCoordinateMap p}
    (hp : Nat.Prime p)
    (A₀ : RefinedAffineMap.StableRegularApproximation hp F₀)
    (A₁ : RefinedAffineMap.StableRegularApproximation hp F₁)
    {M L : Nat}
    (C : EndpointIdentifiedRelativeAffineCollar hp
      A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L)
    (a : Assignment hp C.cells) : Prop where
  lowerValue : ∀ s : C.cells.VertexSlot,
    (C.cells.slotPoint s).time.1 = 0 →
      vectorValue hp C.cells a (sampleVertex hp C.cells s) =
        A₀.toRegularApproximation.map (C.cells.slotPoint s).spatial
  upperValue : ∀ s : C.cells.VertexSlot,
    (C.cells.slotPoint s).time.1 = 1 →
      vectorValue hp C.cells a (sampleVertex hp C.cells s) =
        A₁.toRegularApproximation.map (C.cells.slotPoint s).spatial
namespace HorizontalVertexFixed
variable {F₀ F₁ : RefinedAffineMap.ContinuousCoordinateMap p}
variable (hp : Nat.Prime p)
variable (A₀ : RefinedAffineMap.StableRegularApproximation hp F₀)
variable (A₁ : RefinedAffineMap.StableRegularApproximation hp F₁)
variable {M L : Nat}
variable (C : EndpointIdentifiedRelativeAffineCollar hp
  A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L)
variable (a : Assignment hp C.cells)
variable (B : HorizontalVertexFixed hp A₀ A₁ C a)
include B
end HorizontalVertexFixed
namespace EndpointBoundaryFixed
variable {F₀ F₁ : RefinedAffineMap.ContinuousCoordinateMap p}
variable (hp : Nat.Prime p)
variable (A₀ : RefinedAffineMap.StableRegularApproximation hp F₀)
variable (A₁ : RefinedAffineMap.StableRegularApproximation hp F₁)
variable {M L : Nat}
variable (C : EndpointIdentifiedRelativeAffineCollar hp
  A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L)
variable (a : Assignment hp C.cells)
variable (B : EndpointBoundaryFixed hp A₀ A₁ C a)
include B
end EndpointBoundaryFixed
end ExplicitAffineRelativeCollar
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


