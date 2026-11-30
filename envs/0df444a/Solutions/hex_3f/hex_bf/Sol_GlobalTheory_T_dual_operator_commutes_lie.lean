-- Prove2me | solution 1 for GlobalTheory.T.dual_operator_commutes_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:39:56.058442+00:00
-- url     : https://prove2.me/submissions/ccc30d26-510a-40dd-9bfe-161b869755ca

import Mathlib
import Definitions.hex_48.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualOperatorCommutesLie
import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_38.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualOperatorCommutesLieStatement
import Theorems.hex_96.hex_78.Thm_GlobalTheory_CompanionTheory_RealCountG_DualComm_dualT_G


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (E : KMod n) (T : E.V →L[ℂ] E.V), (∀ k, T * E.ρ k = E.ρ k * T) → ∀ G : Fin n → Fin n → Module.End ℂ (E.V →L[ℂ] ℂ), IsDualFam E G → ∀ a b ξ, dualT E T (G a b ξ) = G a b (dualT E T ξ) := by
  first | exact @GlobalTheory.CompanionTheory.RealCountG.DualComm.dualT_G | exact GlobalTheory.CompanionTheory.RealCountG.DualComm.dualT_G | (intros; apply GlobalTheory.CompanionTheory.RealCountG.DualComm.dualT_G <;> assumption)
end _root_.GlobalTheory.T
