-- Prove2me | Definitions.hex_b6.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelWordOrderSwap
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelWordOrderSwap
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:30:00.829258+00:00
-- url     : https://prove2.me/theorems/b6eb3d51-e381-5b5e-ac3b-b7f8aa4ab80e
-- title:
--   Wave Kernel Word Order Swap
-- statement:
--   Definitions and structural lemmas for Wave Kernel Word Order Swap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelWordOrderSwap.lean

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpSmooth
import Definitions.hex_6f.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeAverageIsWave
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
namespace GlobalTheory.CompanionTheory.WaveMult.KerSwap
end GlobalTheory.CompanionTheory.WaveMult.KerSwap


