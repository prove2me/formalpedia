-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobGL.LeftTr.contDiffOn_Rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:13:52.886323+00:00
-- url     : https://prove2.me/submissions/c003aca3-099b-4388-8a73-565c1a06a3a3

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_44.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftTranslateRightDerivative
import Theorems.hex_4e.hex_c4.Thm_GlobalTheory_CompanionTheory_SobGL_LeftTr_isOpen_gls
import Theorems.hex_d2.hex_23.Thm_GlobalTheory_CompanionTheory_SobGL_LeftTr_contDiffOn_along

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.LeftTr
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.SobGL.LeftTr
theorem _root_.solution {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) (X : Mat n) :
    ContDiffOn ℝ ∞ (Rd X f) (GLs n) :=
  contDiffOn_along (isOpen_gls n) hf (rmul X)
end GlobalTheory.CompanionTheory.SobGL.LeftTr
