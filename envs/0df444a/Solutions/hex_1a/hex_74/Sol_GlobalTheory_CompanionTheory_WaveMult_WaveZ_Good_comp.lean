-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveZ.Good.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:37:31.977073+00:00
-- url     : https://prove2.me/submissions/92b51562-93fd-4a39-a4e1-368dc753022d

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdEqFderiv
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpSmooth
import Definitions.hex_df.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWave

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
    Good (fun f => Φ (Ψ f)) := by
  obtain ⟨s₁, c₁, d₁⟩ := h
  obtain ⟨s₂, c₂, d₂⟩ := k
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    exact s₁ _ (s₂ U hU)
  · intro F F' hF x hx
    exact c₁ (Ψ F) (Ψ F') (fun y hy => c₂ F F' hF y hy) x hx
  · intro U hU t g hg
    exact (d₁ (fun s => Ψ (U s)) (s₂ U hU) t g hg).trans
      (c₁ (GlobalTheory.CompanionTheory.WaveMult.WaveZ.Dt (fun s => Ψ (U s)) t) (Ψ (GlobalTheory.CompanionTheory.WaveMult.WaveZ.Dt U t))
        (fun y hy => d₂ U hU t y hy) g hg)
end Good
end GlobalTheory.CompanionTheory.WaveMult.WaveZ
