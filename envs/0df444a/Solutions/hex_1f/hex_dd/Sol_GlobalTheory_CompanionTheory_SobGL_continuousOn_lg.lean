-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobGL.continuousOn_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:27:13.187623+00:00
-- url     : https://prove2.me/submissions/e7005139-57f0-45f9-b17c-9b95eca8658e

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevel
import Theorems.hex_26.hex_ce.Thm_GlobalTheory_CompanionTheory_SobGL_lgArg_continuous
import Theorems.hex_ca.hex_96.Thm_GlobalTheory_CompanionTheory_SobGL_one_le_lgArg
import Theorems.hex_03.hex_ad.Thm_GlobalTheory_CompanionTheory_SobGL_continuousOn_matInv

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL
namespace GlobalTheory.CompanionTheory.SobGL
theorem _root_.solution {n : ℕ} : ContinuousOn (lg (n := n)) (GLs n) := by
  have hp : ContinuousOn (fun y : Mat n => (y, y⁻¹)) (GLs n) :=
    continuousOn_id.prodMk continuousOn_matInv
  have h := lgArg_continuous.comp_continuousOn hp
  exact ContinuousOn.log h fun y _ => (lt_of_lt_of_le one_pos (one_le_lgArg (y, y⁻¹))).ne'
end GlobalTheory.CompanionTheory.SobGL
