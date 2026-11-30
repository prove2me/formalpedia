-- Prove2me | solution 1 for PositivityTheory.RgBcC.S0sq_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:00:31.942211+00:00
-- url     : https://prove2.me/submissions/7df30c48-d726-46bc-9342-8dd9cfa4c941

import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
import Definitions.hex_7f.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SymZeroCommFrameMatrix
import Theorems.hex_39.hex_9a.Thm_PositivityTheory_RgBcC_lefS_zero
import Theorems.hex_af.hex_7b.Thm_P2M_PositivityTheory_RgBcC_gam_mul__e461c2cc89bf
import Theorems.hex_70.hex_03.Thm_PositivityTheory_RgBcC_cj_mul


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
theorem _root_.solution : lefS n lam 0 * lefS n lam 0 = lefS n lam 0 := by
  rw [lefS_zero, cj_mul hu, ← mul_kronecker_mul, gam_mul' hu hG, mul_zero, mul_one]
end PositivityTheory.RgBcC
