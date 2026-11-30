-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.cayley_mul_inverse_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:51:26.625831+00:00
-- url     : https://prove2.me/submissions/55f91dda-f44b-4c56-bd5f-227cd7b37e60

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_e4.hex_a5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GramDiagUnitary
import Definitions.hex_e3.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CayleyMulConjTranspose
import Definitions.hex_c5.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CayleyInverseConjTransposeMulApply
import Theorems.hex_20.hex_f1.Thm_PositivityTheory_Rg_Sw_KAKB_cayley_mul_inverse


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Matrix
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.KAKA PositivityTheory.Rg.Sw.KAKB
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution (X : M2 n) : C0 n * (C1 n * X) = X := by
  rw [← Matrix.mul_assoc, cayley_mul_inverse, Matrix.one_mul]
end PositivityTheory.Rg.Sw.AbsSt
