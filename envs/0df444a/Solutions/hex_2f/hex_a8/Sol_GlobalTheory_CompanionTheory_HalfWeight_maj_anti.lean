-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeight.maj_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:16.34264+00:00
-- url     : https://prove2.me/submissions/450ed61c-0ff3-4f3c-bc57-b60e4d8b8841

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_f6.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnPhi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight
namespace GlobalTheory.CompanionTheory.HalfWeight
theorem _root_.solution {σ τ : ℝ} (h : σ ≤ τ) (t : ℝ) : maj τ t ≤ maj σ t := by
  unfold maj
  apply Real.rpow_le_rpow_of_exponent_le
  · nlinarith [sq_nonneg ‖t‖]
  · linarith
end GlobalTheory.CompanionTheory.HalfWeight
