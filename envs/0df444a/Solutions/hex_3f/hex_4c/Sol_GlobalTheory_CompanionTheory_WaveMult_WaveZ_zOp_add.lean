-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveZ.zOp_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:25:36.445062+00:00
-- url     : https://prove2.me/submissions/b21ef0cd-ec8e-40e5-bc47-f7ab42396f15

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdEqFderiv
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpSmooth
import Definitions.hex_df.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWave
import Theorems.hex_6e.hex_ca.Thm_GlobalTheory_CompanionTheory_WaveMult_Swap_gel_add
import Theorems.hex_db.hex_c1.Thm_GlobalTheory_CompanionTheory_WaveMult_Swap_zOp_smooth
import Theorems.hex_f4.hex_4c.Thm_GlobalTheory_CompanionTheory_WaveMult_gel_agree_GLs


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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.WaveZ
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveMult.WaveZ
theorem _root_.solution (hR : RCalc) (w : List (Bool × ℕ)) {f f' : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n))
    (hf' : ContDiffOn ℝ ∞ f' (GLs n)) : Set.EqOn (zOp w (f + f')) (zOp w f + zOp w f') (GLs n) := by
  induction w with
  | nil =>
    intro x _
    rfl
  | cons p w ih =>
    obtain ⟨s, m⟩ := p
    intro x hx
    show PositivityTheory.RgBcC.gel s m (PositivityTheory.RgBcC.zOp w (f + f')) x =
      PositivityTheory.RgBcC.gel s m (PositivityTheory.RgBcC.zOp w f) x +
        PositivityTheory.RgBcC.gel s m (PositivityTheory.RgBcC.zOp w f') x
    rw [GlobalTheory.CompanionTheory.WaveMult.gel_agree_GLs s m ih x hx]
    exact GlobalTheory.CompanionTheory.WaveMult.Swap.gel_add hR (GlobalTheory.CompanionTheory.WaveMult.Swap.zOp_smooth hR w hf)
      (GlobalTheory.CompanionTheory.WaveMult.Swap.zOp_smooth hR w hf') s m hx
end GlobalTheory.CompanionTheory.WaveMult.WaveZ
