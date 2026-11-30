-- Prove2me | solution 1 for Scott1982.InfoSys.lamForgetFinset_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:18:54.546136+00:00
-- url     : https://prove2.me/submissions/acd04af3-6830-4653-bb46-aa9528c28aae

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution : lamForgetFinset A (∅ : Finset (LamToken A)) = ∅ :=
  rfl
end Scott1982.InfoSys
