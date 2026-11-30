-- Prove2me | Definitions.hex_54.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivTwoClm
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivTwoClm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:00:37.043052+00:00
-- url     : https://prove2.me/theorems/549f3d4c-8f91-5815-9bb2-f1a1c9ff2f2a
-- title:
--   Iterated Deriv Two Clm
-- statement:
--   Definitions and structural lemmas for Iterated Deriv Two Clm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IteratedDerivTwoClm.lean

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
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
namespace GlobalTheory.CompanionTheory.WaveField
open PositivityTheory.RgBcC PositivityTheory.RgBcC.VC
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
end GlobalTheory.CompanionTheory.WaveField


