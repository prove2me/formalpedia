-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.dualF_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:29:27.034081+00:00
-- url     : https://prove2.me/submissions/6d1f2064-10fe-49ef-aad3-db75d89ca99f

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_23.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualFWeightLe
import Theorems.hex_af.hex_a5.Thm_GlobalTheory_CompanionTheory_Parseval_geom_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval
namespace GlobalTheory.CompanionTheory.Parseval
theorem _root_.solution : ∀ (h : Ad3.LR.M22) (ζ : ℝ), (Matrix.of h).det ≠ 0 →
    ((1 + ‖GlobalTheory.CompanionTheory.Parseval.dualF h ζ‖) ^ 2)⁻¹ ≤ 4 * GlobalTheory.CompanionTheory.Parseval.wt
      (|(Matrix.of h).det| / Real.sqrt (h 0 1 ^ 2 + h 1 1 ^ 2))
      ((h 0 0 * h 0 1 + h 1 0 * h 1 1) / (h 0 1 ^ 2 + h 1 1 ^ 2)) ζ := by
  intro h ζ hD
  have hdet : (Matrix.of h).det = h 0 0 * h 1 1 - h 0 1 * h 1 0 := by
    rw [Matrix.det_fin_two]
    rfl
  have h0 := norm_le_pi_norm (dualF h ζ) 0
  have h1 := norm_le_pi_norm (dualF h ζ) 1
  rw [Real.norm_eq_abs] at h0 h1
  exact geom_real (h 0 0) (h 0 1) (h 1 0) (h 1 1) ζ _ _ hdet hD (norm_nonneg _) h0 h1
end GlobalTheory.CompanionTheory.Parseval
