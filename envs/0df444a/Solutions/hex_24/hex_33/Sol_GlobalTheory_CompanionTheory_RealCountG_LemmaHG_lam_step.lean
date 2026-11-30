-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.LemmaHG.lam_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:07:34.618257+00:00
-- url     : https://prove2.me/submissions/07718faf-4c6d-4ead-a780-f5ecd3e16de0

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Definitions.hex_25.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBound
import Theorems.hex_a3.hex_b1.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_ex_mk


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.LemmaHG
open GlobalTheory.CompanionTheory.RealCount.LemmaH
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCountG.LemmaHG
theorem _root_.solution (lam : Fin n → ℤ) (hl : Antitone lam) (i : ℕ) (h : i + 1 < n) :
    ex (fun a => 2 * (lam a : ℝ)) (i + 1) ≤ ex (fun a => 2 * (lam a : ℝ)) i := by
  rw [ex_mk _ h, ex_mk _ (show i < n by omega)]
  have := hl (show (⟨i, by omega⟩ : Fin n) ≤ ⟨i + 1, h⟩ from Fin.mk_le_mk.2 (by omega))
  have h2 : ((lam ⟨i + 1, h⟩ : ℤ) : ℝ) ≤ ((lam ⟨i, by omega⟩ : ℤ) : ℝ) := by exact_mod_cast this
  linarith
end GlobalTheory.CompanionTheory.RealCountG.LemmaHG
