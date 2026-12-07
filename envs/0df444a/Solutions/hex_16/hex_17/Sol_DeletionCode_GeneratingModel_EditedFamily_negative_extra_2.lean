-- Prove2me | solution 2 for DeletionCode.GeneratingModel.EditedFamily.negative_extra
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:48:13.15109+00:00
-- url     : https://prove2.me/submissions/89772d6a-f4e4-4443-ab05-10a0b44ff29b

import Definitions.hex_ac.hex_04.Def_DeletionCode_ConcreteModel
import Definitions.hex_00.hex_21.Def_DeletionCode_SupportComponents
import Mathlib.Data.Fintype.Quotient
import Definitions.hex_40.hex_8c.Def_DeletionCode_GeneratingModel
set_option autoImplicit true
open DeletionCode DeletionCode.GeneratingModel
open Windows HeaderRecovery PathMemory SelectedWindows RootSelection ConcreteModel
variable {B : Type*} {k : ℕ}
theorem solution (E : EditedFamily B k) (b : B) :
    E.family.extra b false = negativeExtra k (E.header b) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
