-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntPR.arg_u_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:49.542423+00:00
-- url     : https://prove2.me/submissions/febdcb10-98d3-4f62-bdc2-f6e40b638669

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZInvLe
import Theorems.hex_d7.hex_e9.Thm_GlobalTheory_CompanionTheory_HalfIntPR_re_u

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntPR
open Complex
open UpperHalfPlane hiding I
namespace GlobalTheory.CompanionTheory.HalfIntPR
theorem _root_.solution {Y : ℝ} (hY : 0 < Y) (T : ℝ) : Complex.arg ((Y : ℂ) - I * (T : ℂ)) ≠ Real.pi := by
  intro h
  have := Complex.arg_eq_pi_iff.1 h
  rw [re_u] at this
  linarith [this.1]
end GlobalTheory.CompanionTheory.HalfIntPR
