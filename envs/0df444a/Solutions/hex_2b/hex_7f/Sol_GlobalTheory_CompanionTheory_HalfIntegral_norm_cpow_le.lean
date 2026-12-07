-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntegral.norm_cpow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:45.779487+00:00
-- url     : https://prove2.me/submissions/83cd30e9-a212-4100-a8f8-7db528cdd576

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_48.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFourierIntegrationByParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S MeasureTheory Complex Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntegral
namespace GlobalTheory.CompanionTheory.HalfIntegral
theorem _root_.solution (z w : ℂ) (hz : z ≠ 0) :
    ‖z ^ w‖ ≤ ‖z‖ ^ w.re * Real.exp (Real.pi * |w.im|) := by
  rw [Complex.norm_cpow_of_ne_zero hz, div_eq_mul_inv, ← Real.exp_neg]
  have h : -(arg z * w.im) ≤ Real.pi * |w.im| := by
    calc -(arg z * w.im) ≤ |arg z * w.im| := neg_le_abs _
      _ = |arg z| * |w.im| := abs_mul _ _
      _ ≤ Real.pi * |w.im| := by
        gcongr
        exact Complex.abs_arg_le_pi z
  gcongr
end GlobalTheory.CompanionTheory.HalfIntegral
