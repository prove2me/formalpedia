-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RCalc.DA_bracket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:20:31.018451+00:00
-- url     : https://prove2.me/submissions/4008dfb5-e87f-4fe3-a83c-52e981af3fdc

import Mathlib
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Theorems.hex_18.hex_fd.Thm_GlobalTheory_CompanionTheory_RCalc_DA_apply
import Theorems.hex_61.hex_e8.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_bracket
import Theorems.hex_57.hex_d7.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_congr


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
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.RCalc
theorem _root_.solution (X Y : Mat n) : DA n V X * DA n V Y - DA n V Y * DA n V X = DA n V (X * Y - Y * X) := by
  ext h : 1
  refine Sm_ext fun g hg => ?_
  show (DA n V X (DA n V Y h)).1 g - (DA n V Y (DA n V X h)).1 g = (DA n V (X * Y - Y * X) h).1 g
  rw [DA_apply _ _ hg, DA_apply _ _ hg, DA_apply _ _ hg, Rd_congr X (fun _ hy => DA_apply Y h hy) hg,
    Rd_congr Y (fun _ hy => DA_apply X h hy) hg]
  exact Rd_bracket X Y h.2.1 hg
end GlobalTheory.CompanionTheory.RCalc
