-- Prove2me | Definitions.hex_0d.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelMultiplierLinear
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelMultiplierLinear
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:18:11.155786+00:00
-- url     : https://prove2.me/theorems/0d60c642-8440-59a6-bb3b-b4547d1ab94d
-- title:
--   Kernel Multiplier Linear
-- statement:
--   Definitions and structural lemmas for Kernel Multiplier Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelMultiplierLinear.lean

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


