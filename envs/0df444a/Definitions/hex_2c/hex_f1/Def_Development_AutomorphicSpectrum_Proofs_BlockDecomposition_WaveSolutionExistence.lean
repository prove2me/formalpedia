-- Prove2me | Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:47:25.476046+00:00
-- url     : https://prove2.me/theorems/2cf13417-0724-5524-a22c-e2a356736c39
-- title:
--   Wave Solution Existence
-- statement:
--   Definitions and structural lemmas for Wave Solution Existence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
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
namespace GlobalTheory.CompanionTheory.WaveAll
variable {n : ℕ}
section Ops
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
end Ops
def cut (R : ℝ) (y : Mat n) : ℝ := Real.smoothTransition (R + 1 - lg y)
def cutSec {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (R : ℝ) (f : Mat n → V) : Mat n → V :=
  fun y => cut R y • f y
end GlobalTheory.CompanionTheory.WaveAll


