-- Prove2me | Definitions.hex_45.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureFunctionThetaSeriesInvarianceStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureFunctionThetaSeriesInvarianceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:49:31.189161+00:00
-- url     : https://prove2.me/theorems/45b25d0f-e746-5010-a12d-18bd68d51ce3
-- title:
--   Pure Function Theta Series Invariance Statement
-- statement:
--   Definitions and structural lemmas for Pure Function Theta Series Invariance Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PureFunctionThetaSeriesInvarianceStatement.lean

import Mathlib
import Definitions.hex_18.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureFunctionThetaSeriesInvariance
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


