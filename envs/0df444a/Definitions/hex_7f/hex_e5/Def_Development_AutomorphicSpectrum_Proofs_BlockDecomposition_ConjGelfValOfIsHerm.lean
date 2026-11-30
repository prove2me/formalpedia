-- Prove2me | Definitions.hex_7f.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjGelfValOfIsHerm
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjGelfValOfIsHerm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:14:51.820675+00:00
-- url     : https://prove2.me/theorems/7fe5d5df-10c4-59c0-afb7-1b6cca6a0785
-- title:
--   Conj Gelf Val Of Is Herm
-- statement:
--   Definitions and structural lemmas for Conj Gelf Val Of Is Herm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjGelfValOfIsHerm.lean

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_ae.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandSeriesShiftIdentity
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.WaveMult
end GlobalTheory.CompanionTheory.WaveMult


