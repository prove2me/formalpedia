-- Prove2me | solution 1 for GlobalTheory.T.skew_hermitian_unitary_flow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:04:49.773034+00:00
-- url     : https://prove2.me/submissions/d6c37059-0cd9-4bb0-90e3-656f35ccbcf7

import Mathlib
import Definitions.hex_ae.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SkewHermitianUnitaryFlow
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_76.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SkewHermitianUnitaryFlowStatement
import Theorems.hex_56.hex_f7.Thm_GlobalTheory_CompanionTheory_WaveSpd_UnitaryCurve_exists_unitary_curve


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (Y : Mat n), Yᴴ = -Y → ∃ c : ℝ → Matrix.unitaryGroup (Fin n) ℂ, Continuous c ∧ c 0 = 1 ∧ (∀ s t, c (s + t) = c s * c t) ∧ HasDerivAt (fun t => (c t).1) Y 0 := by
  first | exact @GlobalTheory.CompanionTheory.WaveSpd.UnitaryCurve.exists_unitary_curve | exact GlobalTheory.CompanionTheory.WaveSpd.UnitaryCurve.exists_unitary_curve | (intros; apply GlobalTheory.CompanionTheory.WaveSpd.UnitaryCurve.exists_unitary_curve <;> assumption)
end _root_.GlobalTheory.T
