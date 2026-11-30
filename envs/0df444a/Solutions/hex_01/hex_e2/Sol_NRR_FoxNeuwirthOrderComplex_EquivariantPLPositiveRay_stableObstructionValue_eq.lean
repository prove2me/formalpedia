-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay.stableObstructionValue_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:32:24.276905+00:00
-- url     : https://prove2.me/submissions/970c8a8e-d074-48e7-8ea1-50e8a33661be

import Definitions.hex_c6.hex_e7.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZeroFreeMaps
import Definitions.hex_13.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismStableRelativeBoundary
import Definitions.hex_d0.hex_72.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableObstructionCount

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
    (hp : Nat.Prime p) (F : ZeroFreeMap hp)
    (A : StableRegularApproximation hp F.map) :
    stableObstructionValue hp F = A.zeroCount := by
  unfold stableObstructionValue
  exact HPL hp F F (ZeroFreeHomotopy.refl hp F)
    (chosenStableApproximation hp F) A
end NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay
