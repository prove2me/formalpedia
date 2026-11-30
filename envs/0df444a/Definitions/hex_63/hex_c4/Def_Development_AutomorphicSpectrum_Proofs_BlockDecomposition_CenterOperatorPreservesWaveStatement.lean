-- Prove2me | Definitions.hex_63.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWaveStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWaveStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:29:30.199363+00:00
-- url     : https://prove2.me/theorems/63c408f3-d3f2-519f-a673-b89d4eb44cd5
-- title:
--   Center Operator Preserves Wave Statement
-- statement:
--   Definitions and structural lemmas for Center Operator Preserves Wave Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CenterOperatorPreservesWaveStatement.lean

import Mathlib
import Definitions.hex_df.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWave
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


