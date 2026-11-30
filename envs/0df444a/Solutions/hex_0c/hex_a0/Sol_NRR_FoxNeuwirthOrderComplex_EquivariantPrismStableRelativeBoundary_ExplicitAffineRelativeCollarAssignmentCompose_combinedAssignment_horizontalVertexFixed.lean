-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose.combinedAssignment_horizontalVertexFixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:10:04.851654+00:00
-- url     : https://prove2.me/submissions/2abca281-27b7-4a51-821f-0e925a9d7ce6

import Definitions.hex_31.hex_c1.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarCompose
import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Definitions.hex_01.hex_b4.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentCompose

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollarCompose
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p N₀ Nmid N₁ M₀ M₁ L₀ L₁ : Nat}
variable {hp : Nat.Prime p}
variable
    (C : RelativeAffineCellSystem hp N₀ Nmid M₀ L₀)
    (D : RelativeAffineCellSystem hp Nmid N₁ M₁ L₁)
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose
theorem _root_.solution
    {F₀ F₁ : RefinedAffineMap.ContinuousCoordinateMap p}
    (A₀ : RefinedAffineMap.StableRegularApproximation hp F₀)
    (A₁ : RefinedAffineMap.StableRegularApproximation hp F₁)
    (EC : EndpointIdentifiedRelativeAffineCollar hp
      A₀.toRegularApproximation.level Nmid M₀ L₀)
    (ED : EndpointIdentifiedRelativeAffineCollar hp
      Nmid A₁.toRegularApproximation.level M₁ L₁)
    (a : Assignment hp EC.cells)
    (b : Assignment hp ED.cells)
    (hseam : SeamCompatible EC.cells ED.cells
      (vectorValue hp EC.cells a) (vectorValue hp ED.cells b))
    (hlower : ∀ s : EC.cells.VertexSlot,
      (EC.cells.slotPoint s).time.1 = 0 →
        vectorValue hp EC.cells a (sampleVertex hp EC.cells s) =
          A₀.toRegularApproximation.map (EC.cells.slotPoint s).spatial)
    (hupper : ∀ s : ED.cells.VertexSlot,
      (ED.cells.slotPoint s).time.1 = 1 →
        vectorValue hp ED.cells b (sampleVertex hp ED.cells s) =
          A₁.toRegularApproximation.map (ED.cells.slotPoint s).spatial) :
    HorizontalVertexFixed hp A₀ A₁ (endpointIdentifiedCollar EC ED)
      (combinedAssignment EC.cells ED.cells a b hseam) := by
  constructor
  · rintro ⟨q, i⟩ htime
    cases q with
    | inl q =>
        have hcomponent : (EC.cells.vertex q i).time.1 = 0 := by
          change (EC.cells.vertex q i).time.1 / 2 = 0 at htime
          linarith
        change vectorValue hp EC.cells a (sampleVertex hp EC.cells (q, i)) =
          A₀.toRegularApproximation.map (EC.cells.slotPoint (q, i)).spatial
        exact hlower (q, i) hcomponent
    | inr q =>
        have hnonneg := (ED.cells.vertex q i).time.2.1
        change (1 + (ED.cells.vertex q i).time.1) / 2 = 0 at htime
        exfalso
        linarith
  · rintro ⟨q, i⟩ htime
    cases q with
    | inl q =>
        have hle := (EC.cells.vertex q i).time.2.2
        change (EC.cells.vertex q i).time.1 / 2 = 1 at htime
        exfalso
        linarith
    | inr q =>
        have hcomponent : (ED.cells.vertex q i).time.1 = 1 := by
          change (1 + (ED.cells.vertex q i).time.1) / 2 = 1 at htime
          linarith
        change vectorValue hp ED.cells b (sampleVertex hp ED.cells (q, i)) =
          A₁.toRegularApproximation.map (ED.cells.slotPoint (q, i)).spatial
        exact hupper (q, i) hcomponent
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose
