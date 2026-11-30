-- Prove2me | solution 1 for NRR.FoxNeuwirthTopCellModelPoint.cellDimension_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:44:54.908521+00:00
-- url     : https://prove2.me/submissions/bc9c8242-a246-48ce-a573-d05190a30fa2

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
theorem _root_.solution
    (hp : Nat.Prime p) (c : FoxNeuwirthTopCell p) :
    cellDimension hp c = p - 1 :=
  rfl
end NRR.FoxNeuwirthTopCellModelPoint
