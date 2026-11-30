-- Prove2me | solution 1 for NRR.FoxNeuwirthTopCellModelPoint.isOpen_cellCarrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:44:14.03807+00:00
-- url     : https://prove2.me/submissions/c06f80c0-000c-4c82-abb3-3dd4b7790bfe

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
    IsOpen (cellCarrier c) := by
  rw [show cellCarrier c = Prod.fst ⁻¹' {c} from rfl]
  exact (isOpen_discrete {c}).preimage continuous_fst
end NRR.FoxNeuwirthTopCellModelPoint
