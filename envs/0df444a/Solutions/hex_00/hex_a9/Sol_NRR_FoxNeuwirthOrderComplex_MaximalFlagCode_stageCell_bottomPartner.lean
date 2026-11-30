-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.stageCell_bottomPartner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:52:37.845036+00:00
-- url     : https://prove2.me/submissions/49bb6d8a-58b3-4262-b793-04a53006b778

import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
import Theorems.hex_80.hex_3d.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_stageCell_ext
import Theorems.hex_e5.hex_f7.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_stageBlock_bottomPartner

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
namespace NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
theorem _root_.solution
    (hp : Nat.Prime p) (z : Code p) {j : Fin p} (hj : 0 < j.1) :
    stageCell (bottomPartner hp z) j = stageCell z j := by
  apply stageCell_ext
  · rfl
  · exact stageBlock_bottomPartner hp z hj
  · rfl
end NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
