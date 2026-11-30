-- Prove2me | Definitions.hex_5a.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BumpConvolutionSupport
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BumpConvolutionSupport
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:59:51.506349+00:00
-- url     : https://prove2.me/theorems/5a920604-e9ff-59af-9bf6-5914fc5d2526
-- title:
--   Bump Convolution Support
-- statement:
--   Definitions and structural lemmas for Bump Convolution Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BumpConvolutionSupport.lean

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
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
namespace GlobalTheory.CompanionTheory.WaveMult
end GlobalTheory.CompanionTheory.WaveMult


