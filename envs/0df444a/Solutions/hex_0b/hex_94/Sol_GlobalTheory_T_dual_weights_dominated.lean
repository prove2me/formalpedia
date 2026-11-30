-- Prove2me | solution 1 for GlobalTheory.T.dual_weights_dominated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:17:06.283872+00:00
-- url     : https://prove2.me/submissions/3b6c6810-21b0-40ad-af5f-bf1a6c9c3719

import Mathlib
import Definitions.hex_03.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightsDominated
import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_a8.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightsDominatedStatement
import Theorems.hex_41.hex_86.Thm_GlobalTheory_CompanionTheory_RealCountG_TopeG_topeG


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
theorem _root_.solution : ∀ {n : ℕ} (lam : Fin n → ℤ), Antitone lam → ∀ (E : KMod n) (T : E.V →L[ℂ] E.V), IsLefK lam E T → (⨆ μ, wtDual E μ) = ⊤ ∧ ∀ μ, wtDual E μ ≠ ⊥ → DomLE (wtR μ) (m0 lam) := by
  first | exact @GlobalTheory.CompanionTheory.RealCountG.TopeG.topeG | exact GlobalTheory.CompanionTheory.RealCountG.TopeG.topeG | (intros; apply GlobalTheory.CompanionTheory.RealCountG.TopeG.topeG <;> assumption)
end _root_.GlobalTheory.T
