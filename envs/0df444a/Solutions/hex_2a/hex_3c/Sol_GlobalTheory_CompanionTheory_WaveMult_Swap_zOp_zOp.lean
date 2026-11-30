-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.Swap.zOp_zOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:23:51.816259+00:00
-- url     : https://prove2.me/submissions/b53be369-1faa-4633-b67c-3032d0cf511a

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpSmooth
import Theorems.hex_db.hex_c1.Thm_GlobalTheory_CompanionTheory_WaveMult_Swap_zOp_smooth
import Theorems.hex_67.hex_6b.Thm_GlobalTheory_CompanionTheory_WaveMult_Swap_gel_zOp
import Theorems.hex_77.hex_49.Thm_GlobalTheory_CompanionTheory_WaveAll_gel_congr
import Theorems.hex_28.hex_22.Thm_GlobalTheory_CompanionTheory_WaveAll_isOpen_GLs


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
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
open GlobalTheory.CompanionTheory.WaveAll
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.Swap
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveMult.Swap
theorem _root_.solution (hR : RCalc) (w w' : List (Bool × ℕ)) {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) :
    Set.EqOn (zOp w (zOp w' f)) (zOp w' (zOp w f)) (GLs n) := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons p w ih =>
    intro x hx
    change gel p.1 p.2 (zOp w (zOp w' f)) x = zOp w' (gel p.1 p.2 (zOp w f)) x
    rw [gel_congr isOpen_GLs ih p.1 p.2 hx]
    exact gel_zOp hR p.1 p.2 w' (zOp_smooth hR w hf) hx
end GlobalTheory.CompanionTheory.WaveMult.Swap
