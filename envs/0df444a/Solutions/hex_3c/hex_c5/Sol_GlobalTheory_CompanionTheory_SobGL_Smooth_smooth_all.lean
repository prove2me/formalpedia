-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobGL.Smooth.smooth_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:14:51.156334+00:00
-- url     : https://prove2.me/submissions/fc6c45f8-71d8-499f-8068-8852d5704fbc

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_b6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmooth
import Theorems.hex_d3.hex_4c.Thm_P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_isOpen_GLs__793f97ae4216
import Theorems.hex_d6.hex_68.Thm_P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_continuous_cm__9e27049b0f02
import Theorems.hex_8e.hex_40.Thm_P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_cm_zero__6e340f0d3982
import Theorems.hex_63.hex_c8.Thm_P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_Rw_contDiffOn__0925bc8903a7
import Theorems.hex_30.hex_49.Thm_P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_Dw_contDiffOn__b3c3dd222645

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
theorem _root_.solution : ∀ n : ℕ, IsOpen (GLs n) ∧ Continuous (cm (n := n)) ∧ cm (n := n) 0 = 0 ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (f : Mat n → V), ContDiffOn ℝ ∞ f (GLs n) →
      (∀ w, ContDiffOn ℝ ∞ (Rw w f) (GLs n)) ∧ ∀ L : List (Idx n), ContDiffOn ℝ ∞ (Dw L f) (GLs n) :=
  fun n => ⟨isOpen_GLs' n, continuous_cm' n, cm_zero' n, fun _ _ _ _ hf =>
    ⟨Rw_contDiffOn' hf, Dw_contDiffOn' hf⟩⟩
end GlobalTheory.CompanionTheory.SobGL.Smooth
