-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose.combinedAssignment_lowerFixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:45:15.34245+00:00
-- url     : https://prove2.me/submissions/956cc4f9-838c-42bc-9f5c-7b77a817c2c5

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
    (a : Assignment hp C)
    (b : Assignment hp D)
    (hseam : SeamCompatible C D (vectorValue hp C a) (vectorValue hp D b))
    (G : Realization p → Fin p → Real)
    (hleft : ∀ s : C.VertexSlot,
      (C.slotPoint s).time.1 = 0 →
        vectorValue hp C a (sampleVertex hp C s) = G (C.slotPoint s).spatial) :
    ∀ s : (combinedCells C D).VertexSlot,
      ((combinedCells C D).slotPoint s).time.1 = 0 →
        vectorValue hp (combinedCells C D) (combinedAssignment C D a b hseam)
            (sampleVertex hp (combinedCells C D) s) =
          G ((combinedCells C D).slotPoint s).spatial := by
  rintro ⟨q, i⟩ htime
  cases q with
  | inl q =>
      have hcomponent : (C.vertex q i).time.1 = 0 := by
        change (C.vertex q i).time.1 / 2 = 0 at htime
        linarith
      change vectorValue hp C a (sampleVertex hp C (q, i)) =
        G (C.slotPoint (q, i)).spatial
      exact hleft (q, i) hcomponent
  | inr q =>
      have hnonneg := (D.vertex q i).time.2.1
      change (1 + (D.vertex q i).time.1) / 2 = 0 at htime
      exfalso
      linarith
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose
