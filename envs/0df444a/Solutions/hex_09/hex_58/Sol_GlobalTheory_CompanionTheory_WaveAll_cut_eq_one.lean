-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveAll.cut_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:04:14.946132+00:00
-- url     : https://prove2.me/submissions/64a159a1-c748-4749-a570-8a6627907631

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveAll
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveAll
theorem _root_.solution {R : ℝ} {y : Mat n} (h : lg y ≤ R) : cut R y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
end GlobalTheory.CompanionTheory.WaveAll
