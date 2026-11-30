-- Prove2me | Definitions.hex_ae.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandSeriesShiftIdentity
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandSeriesShiftIdentity
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:06:34.346025+00:00
-- url     : https://prove2.me/theorems/ae8a5282-b341-572f-acae-fbdd56fba99c
-- title:
--   Gelfand Series Shift Identity
-- statement:
--   Definitions and structural lemmas for Gelfand Series Shift Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandSeriesShiftIdentity.lean

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MultisetEq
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


