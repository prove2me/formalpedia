-- Prove2me | solution 1 for PI.SmithWork.blk_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:26:57.253078+00:00
-- url     : https://prove2.me/submissions/540ae950-70c4-42eb-b58d-85b31fa017a6

import Mathlib
import Definitions.hex_54.hex_82.Def_Formalism_PeriodIntegrals_SmithMat
import Definitions.hex_0a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_IsUnitOneAddVecMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.SmithWork
open Matrix
variable {R : Type*} [CommRing R]
variable {n : ℕ}
namespace PI.SmithWork
theorem _root_.solution (b : R) (D : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    blk b D i.succ 0 = 0 := rfl
end PI.SmithWork
