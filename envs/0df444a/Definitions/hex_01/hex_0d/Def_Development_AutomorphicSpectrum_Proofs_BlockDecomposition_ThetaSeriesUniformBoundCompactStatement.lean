-- Prove2me | Definitions.hex_01.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSeriesUniformBoundCompactStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSeriesUniformBoundCompactStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:46:42.633167+00:00
-- url     : https://prove2.me/theorems/010d62a3-897e-506b-9efe-35e26af033ba
-- title:
--   Theta Series Uniform Bound Compact Statement
-- statement:
--   Definitions and structural lemmas for Theta Series Uniform Bound Compact Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSeriesUniformBoundCompactStatement.lean

import Mathlib
import Definitions.hex_71.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSeriesUniformBoundCompact
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
import Definitions.hex_e0.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureAdelicFunctionFormulaStatement
import Definitions.hex_4c.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedDenominatorsCompactIdeleSetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global PositivityTheory.Rg.Base1 GlobalTheory.CompanionTheory.BasePsi
open scoped ENNReal NNReal Classical


