-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveZ.isWave_zOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:38:28.070974+00:00
-- url     : https://prove2.me/submissions/f5a3efe7-361c-4b72-b1c1-95c7d2aea95b

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdEqFderiv
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpSmooth
import Definitions.hex_df.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWave
import Theorems.hex_66.hex_e6.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveZ_dt_joint
import Theorems.hex_28.hex_e7.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveZ_good_zOp
import Theorems.hex_fd.hex_bf.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveZ_zOp_zero
import Theorems.hex_d0.hex_56.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveZ_zOp_Om
import Theorems.hex_35.hex_e0.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveZ_zOp_mem_CE
import Theorems.hex_1e.hex_8c.Thm_GlobalTheory_CompanionTheory_WaveMult_ZJoint_zOp_joint
import Theorems.hex_cb.hex_6a.Thm_GlobalTheory_CompanionTheory_WaveMult_zOp_agree_GLs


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
theorem _root_.solution : RCalc → ∀ (n : ℕ) (E : KMod n) (u : ℝ → Mat n → E.V) (w : List (Bool × ℕ)),
    IsWave E u → IsWave E (fun t => zOp w (u t)) := by
  intro hR n E u w hu
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have C := GlobalTheory.CompanionTheory.WaveMult.WaveZ.good_zOp (V := E.V) (n := n) w
  refine ⟨GlobalTheory.CompanionTheory.WaveMult.ZJoint.zOp_joint n u w h1,
    fun t => GlobalTheory.CompanionTheory.WaveMult.WaveZ.zOp_mem_CE hR w (h2 t), ?_, ?_⟩
  · intro t g hg
    have hderiv : deriv (fun s => PositivityTheory.RgBcC.zOp w (u s) g) =
        fun s => PositivityTheory.RgBcC.zOp w (GlobalTheory.CompanionTheory.WaveMult.WaveZ.Dt u s) g :=
      funext fun s => C.2.2 u h1 s g hg
    have hsec : ∀ y ∈ PositivityTheory.RgBcC.GLs n,
        GlobalTheory.CompanionTheory.WaveMult.WaveZ.Dt (GlobalTheory.CompanionTheory.WaveMult.WaveZ.Dt u) t y = PositivityTheory.RgBcC.Om (u t) y := by
      intro y hy
      rw [← h3 t y hy, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
      rfl
    show iteratedDeriv 2 (fun s => PositivityTheory.RgBcC.zOp w (u s) g) t =
      PositivityTheory.RgBcC.Om (PositivityTheory.RgBcC.zOp w (u t)) g
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hderiv,
      C.2.2 (GlobalTheory.CompanionTheory.WaveMult.WaveZ.Dt u) (GlobalTheory.CompanionTheory.WaveMult.WaveZ.dt_joint h1) t g hg,
      GlobalTheory.CompanionTheory.WaveMult.zOp_agree_GLs n w
        (GlobalTheory.CompanionTheory.WaveMult.WaveZ.Dt (GlobalTheory.CompanionTheory.WaveMult.WaveZ.Dt u) t) (PositivityTheory.RgBcC.Om (u t)) hsec g hg]
    exact GlobalTheory.CompanionTheory.WaveMult.WaveZ.zOp_Om hR w (h2 t).1 hg
  · intro g hg
    show deriv (fun s => PositivityTheory.RgBcC.zOp w (u s) g) 0 = 0
    rw [C.2.2 u h1 0 g hg, GlobalTheory.CompanionTheory.WaveMult.zOp_agree_GLs n w
      (GlobalTheory.CompanionTheory.WaveMult.WaveZ.Dt u 0) 0 (fun y hy => h4 y hy) g hg]
    exact GlobalTheory.CompanionTheory.WaveMult.WaveZ.zOp_zero hR w hg
end GlobalTheory.CompanionTheory.WaveMult.WaveZ
