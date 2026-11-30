-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobGL.Chart.contDiffOn_Dw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:21:19.846458+00:00
-- url     : https://prove2.me/submissions/bd99afb4-e883-4e3e-94fa-e3f3b9b7332d

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_15.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartPartialEqRightWord
import Theorems.hex_8b.hex_87.Thm_P2M_GlobalTheory_CompanionTheory_SobGL_Chart_isOpen_GLs__8fdcc77e0b00
import Theorems.hex_6e.hex_0e.Thm_GlobalTheory_CompanionTheory_SobGL_Chart_contDiffOn_fderiv_const
import Theorems.hex_19.hex_d2.Thm_GlobalTheory_CompanionTheory_SobGL_Dw_cons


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
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.Chart
namespace GlobalTheory.CompanionTheory.SobGL.Chart
theorem _root_.solution {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : Mat n → V)
    (hf : ContDiffOn ℝ ∞ f (GLs n)) (L : List (Idx n)) : ContDiffOn ℝ ∞ (Dw L f) (GLs n) := by
  induction L with
  | nil => exact hf
  | cons p L ih =>
    rw [Dw_cons]
    exact contDiffOn_fderiv_const isOpen_GLs' ih (bs p)
end GlobalTheory.CompanionTheory.SobGL.Chart
