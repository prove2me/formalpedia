-- Prove2me | Definitions.hex_ba.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSpaceCompleteStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSpaceCompleteStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T03:18:05.716029+00:00
-- url     : https://prove2.me/theorems/ba91e4d2-0449-5c5f-a24f-505b3d339eef
-- title:
--   Sobolev Space Complete Statement
-- statement:
--   Definitions and structural lemmas for Sobolev Space Complete Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevSpaceCompleteStatement.lean

import Mathlib
import Definitions.hex_37.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSpaceComplete
import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_f5.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty ENNReal
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace


