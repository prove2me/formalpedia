-- Prove2me | Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqSumOfKernel
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqSumOfKernel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:54:24.01914+00:00
-- url     : https://prove2.me/theorems/451423a4-4447-5e5f-9b7c-42bb0d404616
-- title:
--   Act Eq Sum Of Kernel
-- statement:
--   Definitions and structural lemmas for Act Eq Sum Of Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ActEqSumOfKernel.lean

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
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.WaveMult
end GlobalTheory.CompanionTheory.WaveMult


