-- Prove2me | Definitions.hex_ad.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsWaveTranslateSub
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsWaveTranslateSub
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:59:01.533523+00:00
-- url     : https://prove2.me/theorems/ad13d0dd-6e8a-5fe7-83a5-262cfb94ce2c
-- title:
--   Is Wave Translate Sub
-- statement:
--   Definitions and structural lemmas for Is Wave Translate Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsWaveTranslateSub.lean

import Mathlib
import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.WaveInv
open PositivityTheory.RgBcC PositivityTheory.RgBcC.VC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
end GlobalTheory.CompanionTheory.WaveInv


