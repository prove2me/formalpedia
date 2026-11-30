-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay.negativeReference_stableObstructionValue_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:33:26.353244+00:00
-- url     : https://prove2.me/submissions/9c712067-4527-4a6e-ad4c-49211cd457d4

import Definitions.hex_c6.hex_e7.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZeroFreeMaps
import Definitions.hex_13.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismStableRelativeBoundary
import Definitions.hex_d0.hex_72.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableObstructionCount
import Theorems.hex_01.hex_e2.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPLPositiveRay_stableObstructionValue_eq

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
open Geometry
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay
variable {p : Nat}
open EquivariantCoordinateHomotopy
open EquivariantPrismStableRelativeBoundary
open RefinedAffineMap
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay
theorem _root_.solution
    (HPL : StableHomotopyInvarianceTheorem) (hp : Nat.Prime p) :
    stableObstructionValue hp (negativeReferenceZeroFreeMap hp) = 0 := by
  rw [stableObstructionValue_eq HPL hp (negativeReferenceZeroFreeMap hp)
    (negativeReferenceStableApproximation hp)]
  exact negativeReferenceStableApproximation_zeroCount hp
end NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay
