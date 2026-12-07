-- Prove2me | solution 1 for GlobalTheory.T.lintegral_majorant_fiber_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:38.410045+00:00
-- url     : https://prove2.me/submissions/fdd12c82-b9c7-4c56-8234-49c3c30dd807

import Mathlib
import Definitions.hex_5c.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantFiberBound
import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_03.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantFiberBoundStatement
import Theorems.hex_7e.hex_b5.Thm_GlobalTheory_CompanionTheory_MajC_TB_lintegral_jm_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ε K : ℝ), 0 < ε → 0 ≤ K → (∀ T₀ : ℝ, 0 < T₀ → ∫⁻ z : ℂ, ENNReal.ofReal (kern (2 * ε) T₀ z) ≤ ENNReal.ofReal K) → ∀ N : ℕ, 2 * ε ≤ N → ∀ (h : M22) (a b : ℂ), a ≠ 0 → 0 < dt h → 0 < ‖eta h‖ → ∫⁻ t : ℂ, ENNReal.ofReal (jm N h t a b) ≤ ENNReal.ofReal (K * ‖a‖ ^ (-ε) * dt h ^ (-2 + ε) * ‖eta h‖ ^ (-2 + 2 * ε) * ((1 + ‖h‖) ^ N)⁻¹ * ((1 + ‖b‖ * ‖eta h‖) ^ N)⁻¹) := by
  first | exact @GlobalTheory.CompanionTheory.MajC.TB.lintegral_jm_le | exact GlobalTheory.CompanionTheory.MajC.TB.lintegral_jm_le | (intros; apply GlobalTheory.CompanionTheory.MajC.TB.lintegral_jm_le <;> assumption)
end _root_.GlobalTheory.T
