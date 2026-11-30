-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveZ.Good.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:50:26.711535+00:00
-- url     : https://prove2.me/submissions/708a82b7-2b74-4043-b768-1f8ab52c2359

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdEqFderiv
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpSmooth
import Definitions.hex_df.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWave
import Theorems.hex_78.hex_65.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveZ_time_differentiableAt
import Theorems.hex_f0.hex_0e.Thm_GlobalTheory_CompanionTheory_WaveMult_ZJoint_Pres_add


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
namespace Good
theorem _root_.solution {Φ Ψ : (Mat n → V) → (Mat n → V)} (h : Good Φ) (k : Good Ψ) :
    Good (fun f => Φ f + Ψ f) := by
  obtain ⟨s₁, c₁, d₁⟩ := h
  obtain ⟨s₂, c₂, d₂⟩ := k
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    exact (s₁ U hU).add (s₂ U hU)
  · intro F F' hF x hx
    show Φ F x + Ψ F x = Φ F' x + Ψ F' x
    rw [c₁ F F' hF x hx, c₂ F F' hF x hx]
  · intro U hU t g hg
    have e₁ := GlobalTheory.CompanionTheory.WaveMult.WaveZ.time_differentiableAt (s₁ U hU) t hg
    have e₂ := GlobalTheory.CompanionTheory.WaveMult.WaveZ.time_differentiableAt (s₂ U hU) t hg
    exact ((e₁.hasDerivAt.add e₂.hasDerivAt).deriv).trans
      (congrArg₂ (· + ·) (d₁ U hU t g hg) (d₂ U hU t g hg))
end Good
end GlobalTheory.CompanionTheory.WaveMult.WaveZ
