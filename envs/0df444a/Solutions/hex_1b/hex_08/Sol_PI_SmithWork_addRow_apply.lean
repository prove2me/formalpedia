-- Prove2me | solution 1 for PI.SmithWork.addRow_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:28:32.952942+00:00
-- url     : https://prove2.me/submissions/717e2ae4-4b83-46fb-b5d3-185a50145355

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
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace PI.SmithWork
theorem _root_.solution (t : ι → R) (i : ι) (B : Matrix ι ι R) (a c : ι) :
    ((1 + vecMulVec t (Pi.single i 1)) * B) a c = B a c + t a * B i c := by
  rw [add_mul, one_mul, vecMulVec_mul, single_one_vecMul]
  simp [vecMulVec_apply]
end PI.SmithWork
