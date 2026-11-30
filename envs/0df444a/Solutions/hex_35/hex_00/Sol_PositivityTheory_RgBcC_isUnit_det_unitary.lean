-- Prove2me | solution 1 for PositivityTheory.RgBcC.isUnit_det_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:10:03.092107+00:00
-- url     : https://prove2.me/submissions/bcefd748-7477-4fb4-be60-9d4d06bc40a5

import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
import Definitions.hex_7f.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SymZeroCommFrameMatrix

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
variable (hu : IsUnit (sqQ lam)) (hS : SwapLaws)
include hu hS
namespace PositivityTheory.RgBcC
theorem _root_.solution (k : Matrix.unitaryGroup (Fin n) ℂ) : IsUnit (k.1).det := by
  apply Matrix.isUnit_det_of_right_inverse (B := (k.1)ᴴ)
  have h := Unitary.mul_star_self_of_mem k.2
  rwa [Matrix.star_eq_conjTranspose] at h
end PositivityTheory.RgBcC
