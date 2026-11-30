-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay.positiveReference_stableObstructionValue_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:33:27.5646+00:00
-- url     : https://prove2.me/submissions/f3707ef0-3560-437a-9929-7b6b6c7c8419

import Definitions.hex_c6.hex_e7.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZeroFreeMaps
import Definitions.hex_13.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismStableRelativeBoundary
import Definitions.hex_d0.hex_72.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableObstructionCount
import Theorems.hex_01.hex_e2.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPLPositiveRay_stableObstructionValue_eq
import Theorems.hex_f7.hex_fb.Thm_NRR_FoxNeuwirthOrderComplex_ReferenceAffineOrbitCount_referenceZeroCount_ne_zero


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
    (HPL : StableHomotopyInvarianceTheorem)
    (hp : Nat.Prime p) :
    stableObstructionValue hp (positiveReferenceZeroFreeMap hp) ≠ 0 := by
  rw [stableObstructionValue_eq HPL hp (positiveReferenceZeroFreeMap hp)
    (positiveReferenceStableApproximation hp)]
  rw [positiveReferenceStableApproximation_zeroCount]
  exact ReferenceAffineOrbitCount.referenceZeroCount_ne_zero hp
end NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay
