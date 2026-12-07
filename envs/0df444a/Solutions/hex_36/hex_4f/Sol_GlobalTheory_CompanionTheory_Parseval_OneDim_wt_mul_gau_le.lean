-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.OneDim.wt_mul_gau_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:28:43.91154+00:00
-- url     : https://prove2.me/submissions/0660e12a-280c-4c0f-80ee-940acb29c62e

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_09.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProfileIntegrable
import Theorems.hex_3c.hex_a0.Thm_GlobalTheory_CompanionTheory_Parseval_OneDim_wt_le_near
import Theorems.hex_9f.hex_0e.Thm_GlobalTheory_CompanionTheory_Parseval_OneDim_gau_le_far
import Theorems.hex_b2.hex_3c.Thm_GlobalTheory_CompanionTheory_Parseval_gau_nonneg
import Theorems.hex_77.hex_ca.Thm_GlobalTheory_CompanionTheory_Parseval_wt_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.OneDim
open GlobalTheory.CompanionTheory.Parseval
namespace GlobalTheory.CompanionTheory.Parseval.OneDim
theorem _root_.solution {ε a l : ℝ} (hε : 0 < ε) (ha : 0 < a) (hl : l ≠ 0) (ζ : ℝ) :
    wt a l ζ * gau ε ζ ≤ 2 * a / |l| * gau ε ζ + 1 / |l| * wt a l ζ := by
  have hlp : 0 < |l| := abs_pos.2 hl
  have hw := wt_nonneg a l ζ
  have hg := gau_nonneg ε ζ hε
  by_cases h : |ζ| < |l| / 2
  · have h1 := mul_le_mul_of_nonneg_right (wt_le_near ha hl h) hg
    have h2 : 0 ≤ 1 / |l| * wt a l ζ := by positivity
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (gau_le_far hε hl (not_lt.1 h)) hw
    have h2 : 0 ≤ 2 * a / |l| * gau ε ζ := by positivity
    rw [mul_comm (wt a l ζ) (1 / |l|)] at h1
    have : wt a l ζ * gau ε ζ ≤ 1 / |l| * wt a l ζ := by
      rw [mul_comm (1 / |l|)]; rw [mul_comm (1 / |l|)] at h1; exact h1
    linarith
end GlobalTheory.CompanionTheory.Parseval.OneDim
