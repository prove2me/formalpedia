-- Prove2me | solution 1 for GlobalTheory.T.local_unitary_normal_frame_2x2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:37:48.971519+00:00
-- url     : https://prove2.me/submissions/0e0eb0cb-bab3-4a82-9458-aff49947c68b

import Mathlib
import Definitions.hex_2d.hex_61.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalUnitaryNormalFrame2x2
import Definitions.hex_21.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContDiffAtFrameEntry
import Definitions.hex_8f.hex_74.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightedPolynomialHomogeneousCoeffBoundStatement
import Definitions.hex_fe.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsHolomorphicNormalFrameStatement
import Definitions.hex_b1.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalUnitaryNormalFrame2x2Statement
import Theorems.hex_50.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_exists_frame_normal_near


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (G : (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ) (y : Fin d → ℂ), (∀ᶠ y' in 𝓝 y, (G y').PosDef) → (∀ p q, ContDiffAt ℝ 2 (fun y' => G y' p q) y) → ∃ g : (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ, (∀ p q, Differentiable ℂ fun y' => g y' p q) ∧ IsUnit (g y).det ∧ (∀ᶠ y' in 𝓝 y, ((g y')ᴴ * G y' * g y').PosDef) ∧ (∀ p q, ContDiffAt ℝ 2 (fun y' => ((g y')ᴴ * G y' * g y') p q) y) ∧ (g y)ᴴ * G y * g y = 1 ∧ ∀ p q, fderiv ℝ (fun y' => ((g y')ᴴ * G y' * g y') p q) y = 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.FibPt.exists_frame_normal_near | exact GlobalTheory.CompanionTheory.Ar.PB.FibPt.exists_frame_normal_near | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.FibPt.exists_frame_normal_near <;> assumption)
end _root_.GlobalTheory.T
