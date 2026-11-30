-- Prove2me | solution 1 for PositivityTheory.RgBcC.sym_one_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:07:43.477669+00:00
-- url     : https://prove2.me/submissions/5522f6b9-e304-4229-b5f4-51ac4577c971

import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
import Definitions.hex_7f.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SymZeroCommFrameMatrix
import Theorems.hex_15.hex_a5.Thm_PositivityTheory_RgBcC_lefS_apply
import Theorems.hex_3c.hex_c6.Thm_PositivityTheory_RgBcC_cj_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Kronecker ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
variable {n : ℕ} {lam : Fin n → ℤ}
variable (hu : IsUnit (sqQ lam)) (hG : GamMul) (hC : GamCre)
include hu hG
namespace PositivityTheory.RgBcC
theorem _root_.solution : lefS n lam 1 = 1 := by
  rw [lefS_apply, Complex.ofReal_one, one_smul, (hG n).1, one_kronecker_one, cj_one hu]
end PositivityTheory.RgBcC
