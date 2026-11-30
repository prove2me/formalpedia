-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveKer.lg_one_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:06:47.419288+00:00
-- url     : https://prove2.me/submissions/96deaf0c-f06c-49be-a412-27b9b66e8589

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_06.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelExistence
import Theorems.hex_42.hex_4a.Thm_GlobalTheory_CompanionTheory_WaveKer_one_mem_GLs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveKer
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.WaveKer
theorem _root_.solution (hL : LgFacts) (n : ℕ) : 0 ≤ lg (1 : Mat n) := by
  have h := (hL n).1 1 (one_mem_GLs n) 1 (one_mem_GLs n)
  rw [one_mul] at h
  linarith
end GlobalTheory.CompanionTheory.WaveKer
