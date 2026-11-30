-- Prove2me | Definitions.hex_88.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevInequalityOnGroup
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevInequalityOnGroup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:58:46.786977+00:00
-- url     : https://prove2.me/theorems/88a0bbb4-f5af-526a-ac33-77c79316dd35
-- title:
--   Sobolev Inequality On Group
-- statement:
--   Definitions and structural lemmas for Sobolev Inequality On Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevInequalityOnGroup.lean

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_f4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoincareValueBoundOnCubeStatement
import Definitions.hex_69.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeAsRightWordsStatement
import Definitions.hex_bb.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarChartIntegralComparisonStatement
import Definitions.hex_12.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevelStatement
import Definitions.hex_d8.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmoothStatement
import Definitions.hex_a7.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftTranslateRightDerivativeStatement
import Definitions.hex_ff.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartPartialEqRightWordStatement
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
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.SobGL
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end GlobalTheory.CompanionTheory.SobGL


