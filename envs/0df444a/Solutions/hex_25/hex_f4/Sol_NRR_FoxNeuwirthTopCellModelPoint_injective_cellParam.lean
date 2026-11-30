-- Prove2me | solution 1 for NRR.FoxNeuwirthTopCellModelPoint.injective_cellParam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:43:56.691457+00:00
-- url     : https://prove2.me/submissions/9fb4d330-26ae-4dc0-b676-9059edf03f1b

import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_50.hex_6e.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellAtlas

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
variable {p : ℕ}
open NRR.FoxNeuwirthTopCellModelPoint
namespace NRR.FoxNeuwirthTopCellModelPoint
theorem _root_.solution (c : FoxNeuwirthTopCell p) :
    Function.Injective (cellParam c) := by
  intro u v h
  exact congrArg Prod.snd h
end NRR.FoxNeuwirthTopCellModelPoint
