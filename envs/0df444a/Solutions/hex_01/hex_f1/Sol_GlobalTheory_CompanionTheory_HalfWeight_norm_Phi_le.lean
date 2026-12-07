-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeight.norm_Phi_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:45.540604+00:00
-- url     : https://prove2.me/submissions/bc76b98d-9713-483b-9ab8-e83a31f27ed3

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_f6.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnPhi
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_CompanionTheory_HalfWeight_integrable_maj
import Theorems.hex_2f.hex_a8.Thm_GlobalTheory_CompanionTheory_HalfWeight_maj_anti
import Theorems.hex_8a.hex_dd.Thm_GlobalTheory_CompanionTheory_HalfWeight_norm_integrand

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
theorem _root_.solution (a b : ℝ) {σ : ℝ} (hσ : 1 < σ) {s : ℂ} (h : σ ≤ s.re + a + b) (ξ : ℝ) :
    ‖Phi (s / 2 + a) (s / 2 + b) ξ‖ ≤ ∫ t, maj σ t := by
  unfold Phi
  refine norm_integral_le_of_norm_le (integrable_maj hσ) (Eventually.of_forall fun t => ?_)
  rw [norm_integrand]
  exact maj_anti h t
end GlobalTheory.CompanionTheory.HalfWeight
