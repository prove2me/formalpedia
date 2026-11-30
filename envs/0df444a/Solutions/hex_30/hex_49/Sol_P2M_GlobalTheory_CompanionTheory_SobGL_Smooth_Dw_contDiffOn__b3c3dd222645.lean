-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_Dw_contDiffOn__b3c3dd222645
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:38:08.721891+00:00
-- url     : https://prove2.me/submissions/2dfbeba3-7aa8-4cf6-a2a8-d0be35808d0f

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_b6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmooth
import Theorems.hex_d3.hex_4c.Thm_P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_isOpen_GLs__793f97ae4216
import Theorems.hex_bc.hex_21.Thm_P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_contDiffOn_fderiv_apply__6920903d85a1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.Smooth
namespace GlobalTheory.CompanionTheory.SobGL.Smooth
theorem _root_.solution {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) (L : List (Idx n)) :
    ContDiffOn ℝ ∞ (Dw L f) (GLs n) := by
  induction L with
  | nil => exact hf
  | cons p L ih =>
    exact contDiffOn_fderiv_apply' (isOpen_GLs' n) ih contDiffOn_const
end GlobalTheory.CompanionTheory.SobGL.Smooth
