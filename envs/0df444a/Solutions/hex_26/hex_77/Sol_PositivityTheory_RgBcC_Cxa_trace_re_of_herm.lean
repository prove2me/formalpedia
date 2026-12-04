-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxa.trace_re_of_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:32:12.105664+00:00
-- url     : https://prove2.me/submissions/f1855d1c-ca0e-44c6-a608-f863fce1ed45

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
namespace PositivityTheory.RgBcC.Cxa
end PositivityTheory.RgBcC.Cxa
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxa
open PositivityTheory.RgTw (Mat hb)
variable {n : ℕ}
namespace PositivityTheory.RgBcC.Cxa
theorem _root_.solution {A B : Mat n} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := by
  rw [← Complex.conj_eq_iff_re]
  have h := Matrix.trace_conjTranspose (A * B)
  rw [conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm] at h
  exact h.symm
end PositivityTheory.RgBcC.Cxa
