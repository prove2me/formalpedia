-- Prove2me | Definitions.hex_e9.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaParabolicUnitaryStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaParabolicUnitaryStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T18:22:27.967992+00:00
-- url     : https://prove2.me/theorems/e96e9979-ce2d-505d-a8fd-0761f43e0f69
-- title:
--   Iwasawa Parabolic Unitary Statement
-- statement:
--   Definitions and structural lemmas for Iwasawa Parabolic Unitary Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaParabolicUnitaryStatement.lean

import Mathlib
import Definitions.hex_b7.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaParabolicUnitary
import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace


