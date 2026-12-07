-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntegral.norm_ee_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:12.947091+00:00
-- url     : https://prove2.me/submissions/61138d88-c476-485f-a2a7-bba76735c22f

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
theorem _root_.solution (ξ t : ℝ) : ‖ee (-(ξ * t))‖ = 1 := by
  have : (2 * (Real.pi : ℂ) * I * (-((ξ : ℂ) * t))) = ((-(2 * Real.pi * ξ * t) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [ee, this, Complex.norm_exp_ofReal_mul_I]
end GlobalTheory.CompanionTheory.HalfIntegral
