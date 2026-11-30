-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveSpd.sm_calculus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:17:00.640989+00:00
-- url     : https://prove2.me/submissions/2a7f5eef-19f0-4b50-97fa-37d6559df7fe

import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_b9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommute
import Theorems.hex_18.hex_1b.Thm_GlobalTheory_CompanionTheory_WaveSpd_SmCalc_smooth_deriv
import Theorems.hex_79.hex_79.Thm_GlobalTheory_CompanionTheory_WaveSpd_SmCalc_smooth_field
import Theorems.hex_2e.hex_fb.Thm_GlobalTheory_CompanionTheory_WaveSpd_SmCalc_smooth_slice
import Theorems.hex_92.hex_8e.Thm_GlobalTheory_CompanionTheory_WaveSpd_SmCalc_smooth_line
import Theorems.hex_85.hex_5f.Thm_GlobalTheory_CompanionTheory_WaveSpd_SmCalc_deriv_fderiv_comm
import Theorems.hex_d4.hex_2a.Thm_GlobalTheory_CompanionTheory_WaveSpd_SmCalc_contDiff_mulRight
import Theorems.hex_86.hex_af.Thm_GlobalTheory_CompanionTheory_WaveSpd_isOpen_GLs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.WaveSpd
theorem _root_.solution : ∀ {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (u : ℝ → Mat n → W), Sm u → Sm (dt u) ∧ (∀ X : Mat n, Sm (Rt X u)) ∧
      (∀ s, ContDiffOn ℝ ∞ (u s) (GLs n)) ∧ (∀ y ∈ GLs n, ContDiff ℝ ∞ fun s => u s y) ∧
      ∀ (X : Mat n) (s : ℝ), ∀ y ∈ GLs n, dt (Rt X u) s y = Rr X (dt u s) y :=
  fun _ hu => ⟨SmCalc.smooth_deriv isOpen_GLs hu,
    fun X => SmCalc.smooth_field isOpen_GLs hu (SmCalc.contDiff_mulRight X),
    SmCalc.smooth_slice hu, fun _ hy => SmCalc.smooth_line hu hy,
    fun _ s _ hy => SmCalc.deriv_fderiv_comm isOpen_GLs hu _ s hy⟩
end GlobalTheory.CompanionTheory.WaveSpd
