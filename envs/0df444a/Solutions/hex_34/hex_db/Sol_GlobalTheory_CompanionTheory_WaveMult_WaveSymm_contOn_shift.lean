-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveSymm.contOn_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:11:26.921231+00:00
-- url     : https://prove2.me/submissions/4fdad80d-6d33-4536-baf9-7f27ba068150

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_ab.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorAdjointStatement
import Definitions.hex_f5.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveCptBoundedTime
import Definitions.hex_50.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WavePairingTimeSymmetry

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.WaveSymm
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveMult.WaveSymm
theorem _root_.solution {a : ℝ → Mat n → V} (h : Sm a) (t α : ℝ) :
    ContinuousOn (fun p : ℝ × Mat n => a (t + α * p.1) p.2) (Set.univ ×ˢ GLs n) := by
  have h1 : Continuous (fun p : ℝ × Mat n => (t + α * p.1, p.2)) := by fun_prop
  exact ContinuousOn.comp (ContDiffOn.continuousOn h) h1.continuousOn fun p hp => ⟨Set.mem_univ _, hp.2⟩
end GlobalTheory.CompanionTheory.WaveMult.WaveSymm
