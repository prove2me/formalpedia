-- Prove2me | solution 2 for CuspForm.qCoeffLinear_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:19.504095+00:00
-- url     : https://prove2.me/submissions/72f01c8a-2a00-4a26-aebd-9dea56e4a53a

import Mathlib
import Definitions.hex_db.hex_1d.Def_CuspForm_QCoeffLinear

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
theorem solution (M : ℕ) (k : ℤ) (n : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) k) :
    CuspForm.qCoeffLinear M k n f = ModularFormClass.qCoeff (⇑f) n := by 
  rfl
