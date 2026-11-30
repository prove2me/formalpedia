-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin.avoidsOrigin_of_assignmentClose_half_margin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:35:12.515935+00:00
-- url     : https://prove2.me/submissions/07d226f3-5b80-4cf9-8d51-6dd8a5259b91

import Definitions.hex_e0.hex_fd.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyBoundary
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
import Definitions.hex_9c.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyFineMargin
import Theorems.hex_d8.hex_c3.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_retain_localAffineCoordinateNormMargin
import Theorems.hex_9a.hex_da.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RelativeGenericity_avoidsOrigin_of_localAffineCoordinateNormMargin
import Theorems.hex_ee.hex_a6.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RelativeGenericity_retain_localAffineCoordinateNormMargin


set_option autoImplicit true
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
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open StablePatchedHomotopyBoundary
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open RelativeCollarMiddlePrism
open SubdivisionPrismCharts
open EquivariantPrismSubdivisionMargin
open EquivariantPrismGenericPerturbation
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin
theorem _root_.solution
    {N₀ N₁ M L : Nat}
    (hp : Nat.Prime p)
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (base perturbed : Assignment hp C)
    {margin : Real} (hmargin : 0 < margin)
    (hbase : LocalAffineCoordinateNormMargin hp C base margin)
    (hclose : AssignmentClose perturbed base (margin / 2)) :
    ∀ q : C.Cell, AvoidsOrigin (localVertexMap hp C perturbed q) := by
  have hretainedRaw := retain_localAffineCoordinateNormMargin hp C
    perturbed base hbase hclose
  have hretained : LocalAffineCoordinateNormMargin hp C perturbed (margin / 2) := by
    convert hretainedRaw using 1 ; ring
  intro q
  exact avoidsOrigin_of_localAffineCoordinateNormMargin hp C
    perturbed (half_pos hmargin) hretained q
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin
