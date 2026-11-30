-- Prove2me | Definitions.hex_78.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusOnSobolevStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusOnSobolevStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:42:55.712677+00:00
-- url     : https://prove2.me/theorems/78c4f454-fd3c-5ed9-a75b-438b10717f70
-- title:
--   Functional Calculus On Sobolev Statement
-- statement:
--   Definitions and structural lemmas for Functional Calculus On Sobolev Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusOnSobolevStatement.lean

import Mathlib
import Definitions.hex_b8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusOnSobolev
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


